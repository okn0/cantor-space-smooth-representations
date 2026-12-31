"""Exact tests of word_basis.py against exhaustive substitution and elimination.

Run python -B Cantor/check_words.py. Add --cubic for the larger completion in
characteristic two. This checks H, growth and residual membership. It is not
an implementation of the recursive residual presentation procedure.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import argparse

from word_basis import WordBasis, vector, dimensions, growth, substitute, multiple


def rel(*cols):
    return vector(*((sign, 0, map(int, w)) for sign, w in cols))


def standard_presentations():
    add = rel((1, "011"), (1, "101"), (-1, "001"))
    pair = rel((1, "01"), (1, "10"))
    const = rel((1, "01"), (-1, "10"))
    inner_add = rel((1, "0112"), (1, "1012"), (-1, "0012"))
    nested = rel((1, "0122"), (1, "1022"), (-1, "0012"), (-1, "1102"))
    return [
        ("free", [2], [], "infinite", lambda m: 2**m),
        ("zero", [2], [rel((1, "01"))], "zero", lambda m: 0),
        ("one", [2], [rel((1, "011"), (-1, "001"))], 0, lambda m: 1),
        ("linear", [2], [add], 1, lambda m: m),
        ("reduced", [2], [add, pair], 1, lambda m: m-1),
        ("unordered", [2], [const], "infinite", lambda m: 2**(m-1)),
        ("hidden", [3], [inner_add, nested], "infinite",
         lambda m: m * 2**(m-1) - 2**m + 1),
    ]

def cube(r):
    return vector(*(((-1)**sum(s), 0, s+(0,1)) for s in product(range(2),repeat=r+1)))


def rank_from_all_maps(relations, m, p):
    """Independent substitution loop. Eliminate in the opposite word order."""
    pivots = {}
    for rel0 in relations:
        size = len(next(iter(rel0))[1])
        for a in product(range(size), repeat=m):
            col = Counter()
            for (j, w), c in rel0.items():
                col[j, tuple(w[i] for i in a)] += c
            x = {k: (c % p if p else Fraction(c))
                 for k, c in col.items() if (c % p if p else c)}
            while x:
                i = min(x)
                if i not in pivots:
                    inv = pow(x[i], -1, p) if p else 1 / x[i]
                    pivots[i] = {k: (c*inv % p if p else c*inv) for k, c in x.items()}
                    break
                z = x[i]
                for k, c in pivots[i].items():
                    y = x.get(k, 0)-z*c
                    if p:
                        y %= p
                    if y:
                        x[k] = y
                    else:
                        x.pop(k, None)
    return len(pivots)


def divisibility():
    checked = 0
    for t in range(1, 5):
        for n in range(t, 7):
            maps = [a for a in product(range(t), repeat=n)
                    if tuple(dict.fromkeys(a)) == tuple(range(t))]
            for u in product(range(2), repeat=t):
                image = {tuple(u[i] for i in a) for a in maps}
                for w in product(range(2), repeat=n):
                    a = multiple(u, w)
                    assert (a is not None) == (w in image)
                    if a is not None:
                        assert a in maps and tuple(u[i] for i in a) == w
                    checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cubic", action="store_true")
    args = parser.parse_args()
    print("ordered word pairs:", divisibility(), flush=True)
    assert substitute(rel((1, "011"), (-1, "100")), (2, 1)) == rel((1, "11"), (-1, "00"))
    assert substitute(rel((1, "011"), (-1, "101")), (2, 2)) == {}
    trials, compared, overlaps = 0, 0, 0
    for p in (0, 2, 3, 5, 7):
        cases = standard_presentations()
        for r in range(1, 4 if args.cubic and p == 2 else 3):
            cases.append((f"cube-{r}", [2], [cube(r)], r,
                          lambda m, i=r: sum(comb(m, t) for t in range(i+1))))
        # The two summands of this presentation represent the same
        # generator via a relabelling. A sum is used to test elimination order.
        cases.append(("diagonal", [2,2], [vector((1, 1, (0,1)), (-1, 0, (1,0)))],
                      "infinite", lambda m: 2**m))
        for name, D, K, expected, formula in cases:
            gb = WordBasis(p).finish(K, visit_limit=50000)
            ser = gb.series(D)
            assert growth(ser) == expected, (name, p, ser)
            hs = dimensions(ser, 12)
            assert hs == [formula(m) for m in range(1, 13)], (name, p, hs)
            for m in range(1, (5 if name.startswith("cube") else 6)+1):
                h = sum(d**m for d in D)-rank_from_all_maps(K, m, p)
                assert hs[m-1] == h, (name, m, p, h)
                compared += 1
            if name == "hidden":
                # The constant on one U lies in the all-map span. A
                # nonconstant indicator of a proper subclopen does not.
                assert not gb.reduce(rel((1, "012"), (1, "102")))
                assert gb.reduce(rel((1, "012")))
            if p == 2:
                print(name, "degree/status", expected, "overlaps", gb.visits,
                      "h[1..6]", hs[:6], flush=True)
            trials += 1
            overlaps += gb.visits
    print(f"PASS: {trials} completions, {compared} rank comparisons, {overlaps} overlaps")


if __name__ == "__main__":
    main()
