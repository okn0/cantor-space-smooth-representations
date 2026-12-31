"""Ordered word reduction for the Cantor-space paper. No external packages.

A word is (summand, tuple of zero-based colours). A vector is a dictionary
from words to integer coefficients, or to Fractions over Q. Use p=0 for
the rational field or supply a prime p. The user can bound overlap visits
in completion, which raises an exception and never declares convergence.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from functools import lru_cache


def vector(*terms):
    """Build a sparse integral vector from (scalar, summand, iterable)."""
    acc = Counter()
    for c, j, w in terms:
        acc[j, tuple(w)] += c
    return {k: v for k, v in acc.items() if v}


def arity(row):
    sizes = {len(w) for j, w in row}
    if len(sizes) != 1 or 0 in sizes:
        raise ValueError("need one positive arity")
    return sizes.pop()


def substitute(row, a):
    """Pull back along arbitrary slot maps, collecting coincident terms."""
    return vector(*((c, j, tuple(w[i] for i in a)) for (j, w), c in row.items()))


def add_scaled(x, y, scale, p):
    for i, b in y.items():
        a = x.get(i, 0) + scale * b
        if p:
            a %= p
        if not a:
            x.pop(i, None)
        else:
            x[i] = a


def monic(row, p):
    c = row[max(row)]
    z = pow(int(c), -1, p) if p else Fraction(1, c)
    return {i: (v*z % p if p else v*z) for i, v in row.items()}


def multiple(u, w):
    """An ordered surjection pulling u to w, if one exists."""
    if len(w) < len(u):
        return None
    first, slots = {}, []
    i = 0
    for a in w:
        if i < len(u) and u[i] == a:
            first.setdefault(a, i)
            slots.append(i)
            i += 1
        elif a in first:
            slots.append(first[a])
        else:
            return None
    return tuple(slots) if i == len(u) else None


def overlaps(u, v):
    """Pairs introducing a new slot on at least one side at every step.

    A shared repeat can be removed after a one-slot self-difference on
    either side. Those extra self-pairs are generated separately.
    """
    if tuple(dict.fromkeys(u)) != tuple(dict.fromkeys(v)):
        return
    m, n = len(u), len(v)
    pairs = [(i, j) for i, a in enumerate(u)
             for j, b in enumerate(v) if a == b]
    path = []

    def visit(r, s):
        if r == m and s == n:
            yield tuple(i for i, _ in path), tuple(j for _, j in path)
        for ij in pairs:
            i, j = ij
            if i > r or j > s or (i < r and j < s):
                continue
            path.append(ij)
            yield from visit(max(r, i+1), max(s, j+1))
            path.pop()
    yield from visit(0, 0)


def single_changes(w):
    """Diagonal pairs and one unequal pair whose two slots have occurred."""
    for t in range(1, len(w)+1):
        for i in range(t):
            for j in range(i+1, t):
                if w[i] == w[j]:
                    pref, post = tuple(range(t)), tuple(range(t, len(w)))
                    yield pref + (i,) + post, pref + (j,) + post


def critical(u, v, same):
    for a, b in overlaps(u, v):
        if not same or a < b:
            yield a, b
    if same:
        yield from single_changes(u)


def restrictions(rows):
    """FS generators for the span under all substitutions on nonempty sets."""
    for row in rows:
        if row:
            m = arity(row)
            for i in range(1, 2**m):
                a = substitute(row, tuple(j for j in range(m) if (i >> j) & 1))
                if a:
                    yield a


class WordBasis:
    def __init__(self, p):
        self.p = p
        self.basis = []
        self.leading = defaultdict(list)
        self.visits = 0
        self.complete = False

    def reduce(self, row):
        out, work = {}, {}
        add_scaled(work, row, 1, self.p)
        while work:
            j, w = max(work)
            for u, rel in self.leading.get(j, ()):
                a = multiple(u, w)
                if a is not None:
                    add_scaled(work, substitute(rel, a), -work[j, w], self.p)
                    break
            else:
                out[j, w] = work.pop((j, w))
        return out

    def _add(self, row):
        r = self.reduce(row)
        if r:
            r = monic(r, self.p)
            j, w = max(r)
            self.leading[j].append((w, r))
            self.basis.append(r)
            self.complete = False

    def finish(self, generators, *, all_maps=True, visit_limit=None):
        if self.basis or self.complete:
            raise ValueError("start with an unused WordBasis")
        seeds = list(restrictions(generators) if all_maps else generators)
        for rel in sorted((x for x in seeds if x), key=arity):
            for a in permutations(range(arity(rel))):
                self._add(substitute(rel, a))
        i = 0
        while i < len(self.basis):
            f = self.basis[i]
            a, u = max(f)
            for j in range(i+1):
                g = self.basis[j]
                b, v = max(g)
                if a != b or len(f) == len(g) == 1:
                    continue
                for l, r in critical(u, v, i == j):
                    self.visits += 1
                    if visit_limit is not None and self.visits > visit_limit:
                        raise RuntimeError("overlap limit, incomplete basis")
                    row = substitute(f, l)
                    add_scaled(row, substitute(g, r), -1, self.p)
                    self._add(row)
            i += 1
        self.complete = True
        return self

    def series(self, palettes):
        """A sum of z^m times products of 1/(1-jz), counting positive arities.

        Each key (m, loops) describes one acyclic path of m proper moves.
        'loops' lists nonzero self-loop multiplicities along that path.
        """
        if not self.complete:
            raise ValueError("finish the basis first")
        result = Counter()
        for j, d in enumerate(palettes):
            lead = [w for w, _ in self.leading.get(j, ())]
            def step(i, w, a):
                # len(w)+1 is a dead state. An inserted letter has to be old.
                if i > len(w):
                    return i
                if i < len(w) and w[i] == a:
                    return i+1
                return i if a in w[:i] else len(w)+1

            @lru_cache(None)
            def paths(state):
                nxt = Counter(tuple(step(i, w, a) for i, w in zip(state, lead))
                              for a in range(d))
                loop = nxt.pop(state, 0)
                loops = (loop,) if loop else ()
                ways = Counter()
                if all(i != len(w) for i, w in zip(state, lead)):
                    ways[0, loops] += 1
                for dest, multiplicity in nxt.items():
                    assert sum(dest) > sum(state)
                    for (m, rest), count in paths(dest).items():
                        ways[m+1, tuple(sorted(loops+rest))] += count*multiplicity
                return ways

            result.update(paths((0,)*len(lead)))
            # Remove the empty word, leaving all terms of positive degree intact.
            result[0, ()] -= 1
        return {k: v for k, v in result.items() if v}


def growth(series):
    """Return 'zero', 'infinite', or the exact finite degree (a nonnegative int)."""
    loopy = [loops for (m, loops), c in series.items() if loops and c > 0]
    if any(max(ls) >= 2 for ls in loopy):
        return "infinite"
    if not loopy:
        # A nonzero functor on all nonempty sets cannot have bounded support.
        if any(c for (m, _), c in series.items() if m > 0):
            raise ValueError("not a series of a functor on all finite maps")
        return "zero"
    return max(map(len, loopy))-1


def dimensions(series, n):
    """Read coefficients through degree n of sum h_m t^m."""
    a = [0]*(n+1)
    for (m, loops), c in series.items():
        if m > n:
            continue
        b = [0]*(n+1)
        b[m] = c
        for w in loops:
            for i in range(m+1, n+1):
                b[i] += w*b[i-1]
        a = [u+v for u, v in zip(a, b)]
    assert a[0] == 0
    return a[1:]
