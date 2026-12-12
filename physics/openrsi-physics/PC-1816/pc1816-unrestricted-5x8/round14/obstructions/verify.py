#!/usr/bin/env python3
"""Verify eight pairwise-incompatible words throughout each signed CKM rectangle."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import isqrt
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
sys.path.insert(0, str(PROJECT / "round13/order5_h51/fourier"))
from capacity_box import exact, enclosure, projector, trace_bounds
sys.path.insert(0, str(PROJECT / "round13/order5_h51/geometry"))
from f3_geometry import S, O, Z, mul, perp, plus
sys.path.insert(0, str(PROJECT / "round13/order5_h51/boxes"))
from verify_boxes import classify as original_grade

WIDTHS = (F(5, 12), F(1, 3), F(5, 12), F(1))
WORDS = list(product(range(3), repeat=6))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def box_for(index, depth):
    require(type(depth) is int and 0 <= depth <= 80 and len(index) == 4, "invalid box depth")
    levels = [(depth + 3 - i) // 4 for i in range(4)]
    require(all(type(x) is int and 0 <= x < 2**l for x, l in zip(index, levels)), "bad cell indices")
    return tuple((w*x/2**l, w*(x+1)/2**l) for x, l, w in zip(index, levels, WIDTHS))


@lru_cache(maxsize=256)
def corners_at(point, sign):
    unitary = exact.u_box_intervals("H_5_1", *((x, x) for x in point), sign)
    U = [[tuple(enclosure(z) for z in x) for x in row] for row in unitary]
    z5 = [tuple(enclosure(x) for x in z) for z in exact.ALG['z5']]
    axes = [tuple(O if i == j else Z for i in range(3)) for j in range(3)]
    rays = axes + [tuple(mul(z5[k*i % 5], U[i][j]) for i in range(3)) for k in range(5) for j in range(3)]
    planes = []
    for p in range(18):
        u, v = [rays[3*(p//3)+j] for j in range(3) if j != p % 3]
        uv = tuple(plus(a, b) for a, b in zip(u, v))
        uiv = tuple(plus(a, (-b[1], b[0])) for a, b in zip(u, v))
        planes.append(tuple(projector(y) for y in (u, v, uv, uiv)))
    lines = {p: projector(perp(rays[p[0]], rays[p[1]])) for p in combinations(range(18),2)}
    return planes, lines


def coefficients(h):
    return tuple(h[:3])+tuple(2*x for x in h[3:])


def norm_bound(h):
    n = sum(v*v for v in h[:3]) + 2*sum(v*v for v in h[3:])
    a = isqrt(n)
    return a + (a*a < n)


def error(h, width, on_plane):
    if on_plane:
        # Shifting H by the identity leaves derivatives on normalized plane vectors unchanged.
        trace = sum(h[:3])
        centered = [3*v - (trace if j < 3 else 0) for j, v in enumerate(h)]
        estimate = 8 * norm_bound(centered) * width
    else:
        estimate = 80 * norm_bound(h) * width
    return -((-estimate.numerator*S)//estimate.denominator)


def positive_compression(form, frame, remainder):
    (al, ah), (bl, bh), (xl, xh), (yl, yh) = [trace_bounds(form, p) for p in frame]
    a, b = al-remainder, bl-remainder
    twice_re = max(abs(xl-ah-bh), abs(xh-al-bl))
    twice_im = max(abs(yl-ah-bh), abs(yh-al-bl))
    return a > 0 and b > 0 and 4*a*b > twice_re**2 + twice_im**2


def verify(entry):
    bounds = box_for(entry["index"], entry["depth"])
    sign = entry["sign"]
    require(type(sign) is int and sign in (-1, 1), "bad phase sheet")
    width = sum((b-a)**2 for a,b in bounds)/8
    corners = [corners_at(t, sign) for t in product(*bounds)]
    hs = []
    for w, h in entry["cuts"]:
        require(len(w)==6 and all(type(v) is int and v in (0,1,2) for v in w), "invalid cut word")
        require(len(h)==9 and all(type(v) is int for v in h), "invalid cut form")
        form, allowance = coefficients(h), error(h, width, True)
        for i, x in enumerate(w):
            require(all(positive_compression(form, planes[3*i+x], allowance) for planes, _ in corners),
                    f"single-word cut {len(hs)} fails on plane {(i,x)}")
        hs.append(h)
    words = entry["words"]
    require(len(words)==len(set(words))==8 and all(type(v) is int and 0<=v<729 for v in words), "wrong clique")
    require(len(entry["mixtures"])==28, "missing clique edge")
    for (a,b), mixture in zip(combinations(words,2),entry["mixtures"]):
        require(mixture and all(type(k) is int and 0<=k<len(hs) and type(n) is int and n>0 for k,n in mixture),
                "invalid mixture")
        h = [-sum(n*hs[k][j] for k,n in mixture) for j in range(9)]
        projs = coefficients(h)
        plane_error, line_error = error(h, width, True), error(h, width, False)
        s,t = [set(3*i+x for i,x in enumerate(WORDS[v])) for v in (a,b)]
        @lru_cache(None)
        def plane_passes(p):
            return all(positive_compression(projs, planes[p], plane_error) for planes,_ in corners)
        for p in s&t:
            require(plane_passes(p), f"clique pair {(a,b)} fails on plane {p}")
        for i,j in product(s-t, t-s):
            p = tuple(sorted((i,j)))
            require(all(trace_bounds(projs, lines[p])[0]>line_error for _,lines in corners)
                    or plane_passes(i) or plane_passes(j),
                    f"clique pair {(a,b)} fails on line {p}")
    return bounds


@lru_cache(None)
def inherited_grade(index, levels, sign):
    return original_grade(index, levels, sign, False)


def check_ancestor(entry):
    depth, indices, sign = entry["depth"], entry["index"], entry["sign"]
    levels = [(depth+3-i)//4 for i in range(4)]
    for d in range(min(depth,20)+1):
        lv = tuple((d+3-i)//4 for i in range(4))
        ix = tuple(x>>(l-k) for x,l,k in zip(indices,levels,lv))
        grade, final = inherited_grade(ix,lv,sign)
        if final or d==20:
            require(grade in ("unresolved","I3_empty_only"), "box outside round-thirteen all-state residual")
            return
    raise ValueError("unresolved round-thirteen ancestor")


def group_check(pairs):
    for entry, region in pairs:
        bounds = verify(entry)
        check_ancestor(entry)
        require(region == {"sign":entry["sign"], "bounds":[[str(a),str(b)] for a,b in bounds], "method":"clique"},
                "region differs from certificate")
    return len(pairs)


def main():
    cases = json.loads(gzip.decompress((HERE/"certificates.json.gz").read_bytes()))
    regions = json.loads((HERE/"regions.json").read_text())
    require(len(regions)==len(cases) and len(cases)>0, "region/certificate count")
    seen = {(e["sign"],e["depth"],tuple(e["index"])) for e in cases}
    require(len(seen)==len(cases), "duplicate region")
    for sign,d,ix in seen:
        for a in range(d):
            ancestor = tuple(x>>((d+3-j)//4-(a+3-j)//4) for j,x in enumerate(ix))
            require((sign,a,ancestor) not in seen, "non-disjoint dyadic region interiors")
    pairs = list(zip(cases, regions))
    jobs = int(os.getenv("R14_CLIQUE_JOBS", min(4,os.cpu_count() or 1)))
    require(jobs>=1, "invalid worker count")
    groups = [pairs[i:i+30] for i in range(0,len(pairs),30)]
    if jobs==1:
        count = sum(map(group_check,groups))
    else:
        with ProcessPoolExecutor(jobs) as pool:
            count = sum(pool.map(group_check,groups))
    volume = sum(F(1,2**(e["depth"]+1)) for e in cases)
    require(count==len(cases), "incomplete replay")
    print(f"Verified {count} all-state clique boxes and {28*count} pair obstructions. "
          f"Their disjoint interiors account for {volume} of the two-sheet chart.")


if __name__ == "__main__":
    main()
