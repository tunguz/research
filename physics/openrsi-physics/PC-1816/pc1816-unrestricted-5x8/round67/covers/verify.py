"""Finite part of the polygon argument and independent common-mean checks."""
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import importlib.util

if not __debug__:
    raise RuntimeError("enable assertions")

def rank(rows):
    pivots = {}
    for r in rows:
        row = list(map(Fraction, r))
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in pivots:
                pivots[i] = [a/x for a in row]
                break
            row = [a-x*b for a, b in zip(row, pivots[i])]
    return len(pivots)


def check_control():
    s = importlib.util.spec_from_file_location(
        "control", Path(__file__).resolve().parent / "../../round43/controls/verify.py")
    c = importlib.util.module_from_spec(s)
    s.loader.exec_module(c)
    A, B = c.cabello()
    support, g = c.check_decompositions(A, B)
    c.verify_cabello(support, A, B, g)
    for side, rays in [(A, 15), (B, 21)]:
        dirs = {}
        rows = []
        m = len(side)
        for i, group in enumerate(side):
            for _, v in group:
                p = [z for x in v for y in v for z in c.mul(x, c.conj(y))]
                dirs[tuple(Fraction(x, c.norm(v)) for x in p)] = p
                rows.append([x*(int(j==i)-int(i==0)) for j in range(1,m) for x in p])
        r = rank(dirs.values())
        assert len(dirs) == rays >= r+3 and rank(rows) == 3*m-1
        print(f"Cabello {m} inputs, {r}-dimensional span, {rays} rays, common-mean nullity one")


def check_cycles():
    # Seven occupied edges have only 2^7 adjacency patterns in cyclic order.
    # A break between successive occupied edges means there is a gap.
    for gaps in range(128):
        def disjoint(i, j):
            if i == j:
                return False
            return all((a+1)%7 != b or gaps >> a & 1 for a,b in ((i,j),(j,i)))
        assert all(disjoint(i, j) for i in (0,1) for j in (3,4))
    # If e has at least two labels, at most one lies off its neighborhood.
    for outside in (0, 1):
        for left in range(4):
            for right in range(4):
                if left+outside >= 3 and right+outside >= 3:
                    assert left >= 2 and right >= 2  # counts capped at three
    print("PASS polygon edge restrictions")


def profiles(m, r):
    return sum(sum(s) <= (m-1)*r+1 and sum(v < r for v in s) >= 2
               for s in combinations_with_replacement(range(3, r+1), m))


if __name__ == "__main__":
    check_cycles()
    check_control()
    expected = ((421, 45), (881, 73), (1672, 109), (2959, 154))
    for m, pair in enumerate(expected, 5):
        assert (profiles(m, 9), profiles(m, 6)) == pair
        print(f"PASS {m} inputs, sorted profiles at dimensions 9 and 6: {pair}")
