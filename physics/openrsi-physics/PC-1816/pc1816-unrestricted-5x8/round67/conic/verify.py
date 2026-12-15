"""Exact arc cover and separation witnesses for all real qutrit conics."""
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")


def positive(coeffs, depth=15):
    """Strict positivity on [0,1] via subdivision of Bernstein coefficients."""
    if min(coeffs) > 0:
        return 1
    assert depth > 0 and min(coeffs[0], coeffs[-1]) > 0
    left, right = [], []
    while coeffs:
        left.append(coeffs[0])
        right.append(coeffs[-1])
        coeffs = [(a+b)/2 for a,b in zip(coeffs, coeffs[1:])]
    return positive(left, depth-1) + positive(right[::-1], depth-1)


def arc(p, l, h, K):
    # v=(x,1-x,-p*x*(1-x)) in the degree-two Bernstein basis
    # after changing variables to x=(1-u)*l+u*h.
    b = [(l, 1-l, -p*l*(1-l)), ((l+h)/2, 1-(l+h)/2, -p*(l+h-2*l*h)/2),
         (h, 1-h, -p*h*(1-h))]
    coeffs = [Q(0)]*5
    for i, v in enumerate(b):
        for j, w in enumerate(b):
            c = sum(v[r]*K[r][s]*w[s] for r in range(3) for s in range(3))
            coeffs[i+j] += c * Q(comb(2,i)*comb(2,j), comb(4,i+j))
    return positive(coeffs)


def witness(items, radius):
    a,b,c,d,e,f = items
    assert all(type(x) is int for x in items)
    K = ((a,b,c), (b,d,e), (c,e,f))
    det = a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b
    assert a+d+f < 0 and f < 0 and det > 0
    S = (d*f-e*e, a*f-c*c, a*d-b*b, c*e-b*f, b*e-c*d, b*c-a*e)
    tr = sum(S[:3])
    norm2 = sum(x*x for x in S)+sum(x*x for x in S[3:])
    assert tr > 0 and tr*tr > radius*radius*(9*norm2-3*tr*tr)
    return K


def check(rows, m, radius):
    n = (m+2)//2
    assert len(rows) == n*20
    total = 0
    for j in range(20):
        low, high = Q(j, 20), Q(j+1, 20)
        curves = []
        for t, r, *items in rows[j*n:j*n+n]:
            l, h = Q(r, 1000+r), Q(1000, 1000+t)
            assert l < Q(1,2) < h
            K = witness(items, radius)
            total += arc(low, l, h, K) + arc(high, l, h, K)
            curves.append((l,h))
        skip = int(m % 2 == 0)
        if skip:
            assert sum(curves[0]) == 1
        intervals = curves[::-1]+[(1-h, 1-l) for l,h in curves[skip:]]
        assert len(intervals) == m+1
        for i,(l,h) in enumerate(intervals):
            for s,t in intervals[i+1:]:
                assert l < s < h < t
                for p in (low, high):
                    assert l*t+(1-l)*(1-t)+p*p*l*(1-l)*t*(1-t) < 0
    print(f"PASS {m} lists, radius {radius}, 20 parameter intervals, "
          f"{len(rows)} witnesses, {total} positive Bernstein pieces")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("arcs.json").read_text())
    for m, r in enumerate((500, 400, 325, 290), 5):
        check(data[str(m)], m, Q(r, 10000))
