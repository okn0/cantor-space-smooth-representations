"""Independent small-case checks for Sections 3-5 and 7 of the Cantor paper.

All identities are checked over Z first. No files, packages, or random input.
"""
from collections import Counter
from itertools import combinations, product


def submasks(k):
    for t in range(1, 2**k):
        yield tuple(i for i in range(k) if t >> i & 1)


def profiles(initial, tail):
    # Aggregate the actual assignments of all tail positions to nonempty
    # subfamilies. No early stopping, even when every colour has appeared.
    slots = tuple(submasks(len(initial)))
    result = Counter()
    for choices in product(slots, repeat=len(tail)):
        sign = (-1)**sum(len(s)-1 for s in choices)
        out = tuple(tuple(dict.fromkeys([first] + [
                    letter for letter, s in zip(tail, choices) if i in s]))
                    for i, first in enumerate(initial))
        result[out] += sign
    return {q: v for q, v in result.items() if v}


def compression():
    count = 0
    for m, n in ((1, 4), (2, 4), (3, 3)):
        for xs in product(range(3), repeat=m):
            for ys in product(range(3), repeat=n):
                fresh = tuple(a for a in dict.fromkeys(ys) if a not in xs)
                expect = profiles(xs, fresh)
                assert profiles(xs, ys) == expect and sum(expect.values()) == 1
                count += 1
    return count


def patterns(length, bound):
    # All equality patterns on a nonempty string with at most bound letters.
    def go(w):
        if len(w) == length:
            yield tuple(w)
            return
        for a in range(min(max(w)+2, bound)):
            yield from go(w+[a])
    yield from go([0])


def mixed(w, pairs):
    out = Counter()
    for swaps in range(2**len(pairs)):
        y = list(w)
        for j, i in enumerate(pairs):
            if swaps >> j & 1:
                y[i], y[i+1] = y[i+1], y[i]
        out[tuple(dict.fromkeys(y))] += (-1)**swaps.bit_count()
    return {z: v for z, v in out.items() if v}


def cancellations():
    count = 0
    for size in range(3, 10):
        for w in patterns(size, size):
            d = len(set(w))
            # First position is an initial sample, hence index 0 cannot move.
            r = (d-1)//2
            for pairs in combinations(range(1, size-1), r+1):
                if all(a+1 < b for a, b in zip(pairs, pairs[1:])):
                    assert not mixed(w, pairs), (w, pairs)
                    count += 1
    for d in range(1, 13):
        pairs = tuple(range(1, d-1, 2))
        assert len(mixed(tuple(range(d)), pairs)) == 2**((d-1)//2)
    return count


def reserve_tests():
    # Distinct labels are supplied on every reserve. Evaluate characteristic
    # functions of all sample patterns by comparing formal evaluation vectors.
    checks = 0
    for n in range(4):
        # Each block contains both colours. Two independent, disjoint families.
        m = 4*(n+1) + 1
        for colour in (0, 1):
            initial = (colour,)*m
            for places in combinations(range(m), n):
                expected = tuple(initial[j] for j in places)
                for shift in (0, 2*(n+1)):
                    sample = Counter()
                    for choices in submasks(n+1):
                        q = list(initial)
                        for i in choices:
                            q[shift+2*i:shift+2*i+2] = [0, 1]
                        assert len(set(q)) == 2
                        sample[tuple(q[j] for j in places)] += (-1)**(len(choices)-1)
                    assert {k:v for k,v in sample.items() if v} == {expected: 1}
                    checks += 1
    return checks


def isolate():
    # In the proof for non-sign simples keep the whole group algebra.
    checked = 0
    for d in range(2, 9):
        ident = tuple(range(d))
        for i, j in combinations(range(d), 2):
            perm = list(ident)
            perm[i], perm[j] = perm[j], perm[i]
            other = [i]*d
            other[i], other[j] = j, i
            out = Counter()
            for choices in product((0, 1), repeat=d):
                u = tuple(other[t] if flag else t for t, flag in enumerate(choices))
                if len(set(u)) == d:
                    out[u] += (-1)**sum(choices)
            assert out == {ident:1, tuple(perm):1}
            checked += 1
    return checked


def main():
    print("integer profile comparisons", compression(), flush=True)
    print("disjoint mixed differences", cancellations(), flush=True)
    print("reserve comparisons", reserve_tests(), flush=True)
    print("isolated permutation coefficients", isolate(), flush=True)
    print("PASS: finite tests of identities, no infinite-limit simulation")


if __name__ == "__main__":
    main()
