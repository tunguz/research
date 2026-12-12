#!/usr/bin/env python3
"""Check common-marginal word constraints and seven-setting cover obstructions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
FOURIER = HERE.parents[1] / "round13/order5_h51/fourier"
sys.path.insert(0, str(FOURIER))
from capacity_box import S, eligible, forms, supports_at, trace_bounds
from verify_capacity import CENTER, admissible_sets, can_cover, load_data

D = 1 << 22
TOP = (F(5, 12), F(1, 3), F(5, 12), F(1))


def require(value, message):
    if not value:
        raise ValueError(message)


def norm_upper(h):
    squared = sum(x*x for x in h[:3]) + 2*sum(x*x for x in h[3:])
    root = isqrt(squared)
    return root + (root*root < squared)


def cell_bounds(bounds, sign):
    possible = supports_at(bounds, sign)[2]
    corners = [supports_at(tuple((x, x) for x in t), sign)[:2] for t in product(*bounds)]
    width = sum((b-a)**2 for a, b in bounds)/8

    @lru_cache(None)
    def error(factor, h):
        x = width*factor*norm_upper(h)*S
        return -((-x.numerator)//x.denominator)

    @lru_cache(None)
    def plane_lower(h, plane):
        """Round D times a valid throughout-cell compression lower bound down."""
        matrix, adjugate, trace = forms(h)
        entries = adjugate[:3] + tuple(x//2 for x in adjugate[3:])
        et, ed = error(24, h), error(24, entries)
        bound = D*norm_upper(h)
        tests = []
        for planes, _ in corners:
            proj = planes[plane]
            a, b = trace_bounds(matrix, proj)
            tlo, thi = trace*S-b-et, trace*S-a+et
            det = trace_bounds(adjugate, proj)[0]-ed
            tests.append((tlo, thi, det))
            # The sign of the smaller root chooses the conservative trace endpoint.
            t = tlo if det <= 0 or tlo <= 0 else thi
            disc = max(0, t*t-4*det*S)
            root = isqrt(disc)
            root += root*root < disc
            bound = min(bound, tlo*D//(2*S), (t-root)*D//(2*S))
        # Independently test both shifted compression coefficients at this bound.
        for tlo, thi, det in tests:
            t = thi if bound >= 0 else tlo
            require(tlo*D >= 2*bound*S and
                    det*D*D - bound*t*D + bound*bound*S >= 0,
                    "shifted compression failed")
        return bound

    @lru_cache(None)
    def line_norm(line):
        e = error(80, (1, 1, 1, 0, 0, 0, 0, 0, 0))
        return [(sum(x for x, _ in lines[line][:3])-e,
                 sum(y for _, y in lines[line][:3])+e) for _, lines in corners]

    @lru_cache(None)
    def line_lower(h, line):
        matrix = forms(h)[0]
        fallback = -D*norm_upper(h)
        bound = -fallback
        for (_, lines), (nlo, nhi) in zip(corners, line_norm(line)):
            q = trace_bounds(matrix, lines[line])[0]-error(80, h)
            den = nhi if q >= 0 else nlo
            if den <= 0:
                return fallback
            bound = min(bound, q*D//den)
        return max(bound, fallback)

    return possible, plane_lower, line_lower


def supports(words, possible):
    if len(words) in (3, 4):
        planes, lines = eligible(tuple(words), possible)
        return planes, [p for p in lines if all(i not in planes for i in p)]
    # Every hitting direction is either on a shared ray's perpendicular
    # plane, or perpendicular to two distinct rays and any further coplanar rays.
    hits = [{i for i, w in enumerate(words) if w[j//3] == j%3} for j in range(18)]
    planes = [i for i, m in enumerate(hits) if len(m) == len(words)]
    lines = []
    for a, b in combinations(range(18), 2):
        if a in planes or b in planes:
            continue
        match = hits[a] | hits[b]
        for c in range(18):
            if tuple(sorted((a, b, c))) in possible:
                match |= hits[c]
        if len(match) == len(words):
            lines.append((a, b))
    return planes, lines


def short_rank(planes, lines):
    if not planes and len(lines) <= 2:
        return True
    common = set(planes) if len(planes) == 1 else set(range(18)) if not planes else set()
    for p in lines:
        common.intersection_update(p)
    return bool(common)


def words_for(case, raw):
    head, tail, step = case["transform"]
    require(sorted(head) == sorted(tail) == [0, 1, 2] and step in (1, 2, 3, 4),
            "invalid seed reindexing")
    seeds = [(head[w[0]], *(tail[w[1+(k*step) % 5]] for k in range(5))) for w in raw[::5]]
    seeds.extend(tuple(map(int, s)) for s in case.get("extra", "").split(",") if s)
    require(all(len(w) == 6 and all(x in (0, 1, 2) for x in w) for w in seeds), "bad seed")
    words = [(w[0], *w[1+k:], *w[1:1+k]) for w in seeds for k in range(5)]
    require(len(set(words)) == len(words), "repeated word")
    return words


def check_case(case, pool, raw):
    region = case["region"]
    bounds = tuple(tuple(map(F, b)) for b in region["bounds"])
    sign = region["sign"]
    require(region["method"] == "weighted" and sign in (1, -1) and len(bounds) == 4 and
            all(0 <= a < b <= top for (a, b), top in zip(bounds, TOP)), "invalid cell")
    words = words_for(case, raw)
    possible, plane_lower, line_lower = cell_bounds(bounds, sign)

    @lru_cache(None)
    def cut(i):
        # For each basis, retain an outcome with the largest plane lower bound.
        # Some setting in a game must exclude the word made of these six outcomes.
        return min(max(plane_lower(pool[i], 3*x+a) for a in range(3)) for x in range(6))

    forbidden = set()
    for ids, coefficients in case["bundles"]:
        require(ids == sorted(set(ids)) and 3 <= len(ids) <= len(words) and
                all(type(x) is int and 0 <= x < len(words) for x in ids), "bad target subset")
        planes, lines = supports([words[i] for i in ids], possible)
        if coefficients:
            require(all(type(i) is int and 0 <= i < len(pool) and type(n) is int and n > 0
                        for i, n in coefficients), "invalid word cut coefficient")
            h = tuple(-sum(n*pool[i][k] for i, n in coefficients) for k in range(9))
            ceiling = -sum(n*cut(i) for i, n in coefficients)
            require(all(plane_lower(h, p) > ceiling for p in planes) and
                    all(line_lower(h, p) > ceiling for p in lines), "target supports escape the cut")
        else:
            require(short_rank(planes, lines), "rank obstruction failed")
        for shift in range(5):
            forbidden.add(sum(1 << (5*(i//5)+(i+shift) % 5) for i in ids))
    maximal = admissible_sets(forbidden, len(words))
    require(not can_cover(maximal, len(words), 7), "seven settings can still cover this word set")
    return len(forbidden)


def split(bounds, axis, side):
    a, b = bounds[axis]
    m = (a+b)/2
    return bounds[:axis] + (((m, b) if side else (a, m)),) + bounds[axis+1:]


def check_partition(cases):
    radius = F(1, 100)
    root = tuple((v-radius, min(t, v+radius)) for v, t in zip(CENTER, TOP)) + ((1-radius, F(1)),)
    def desc(bounds, sign):
        return {"sign": sign, "bounds": [[str(a), str(b)] for a, b in bounds], "method": "weighted"}
    expected = [desc(root, sign) for sign in (1, -1)]
    for sign in (1, -1):
        paths = []
        for case in cases:
            if case["source"] != "cap100" or case["region"]["sign"] != sign:
                continue
            path = case["path"]
            require(path and all(c in "01" for c in path), "bad dyadic Fourier path")
            bounds = root
            for axis, side in enumerate(path):
                bounds = split(bounds, axis % 4, int(side))
            require(case["region"] == desc(bounds, sign), "cell does not match its dyadic path")
            paths.append(path)
        require(paths and len(set(paths)) == len(paths) and
                all(not p.startswith(q) for p in paths for q in paths if p != q) and
                sum(F(1, 2**len(p)) for p in paths) == 1, "incomplete Fourier cover")
    for case in cases:
        if case["source"] == "cap100":
            continue
        require(case["source"].startswith("s6_") and case["path"] == "root", "bad cell ID")
        ids = tuple(map(int, case["source"][3:].split(",")))
        require(len(ids) == 4 and all(0 <= i < 64 for i in ids), "bad cell indices")
        bounds = tuple((t*i/64, t*(i+1)/64) for i, t in zip(ids, TOP))
        require(case["region"] == desc(bounds, case["region"]["sign"]), "dyadic cell differs")
        expected.append(case["region"])
    require(len({(c["sign"], str(c["bounds"])) for c in expected}) == len(expected), "duplicate box")
    return expected


def controls(cases):
    formal = [(0, 0, 0), (0, 1, 2), (1, 2, 1), (2, 0, 2), (2, 1, 0)]
    triples = list(product(range(3), repeat=3))
    balls = [set(w for w in triples if sum(a == b for a, b in zip(w, t)) >= 2) for t in formal]
    require(all(len(b) == 7 for b in balls) and set.union(*balls) == set(triples),
            "five-setting rank relaxation control failed")
    require(not short_rank([], [(0, 1), (2, 3), (4, 5)]), "spurious rank obstruction")
    index = next(i for i, c in enumerate(cases) if c["source"] == "cap100")
    try:
        check_partition(cases[:index] + cases[index+1:])
    except ValueError as e:
        require(str(e) == "incomplete Fourier cover", "incorrect missing-cell rejection")
    else:
        raise ValueError("missing Fourier subcell was accepted")


def main():
    saved = json.loads(gzip.decompress((HERE/"certificates.json.gz").read_bytes()))
    _, raw = load_data()
    pool = list(map(tuple, saved["forms"]))
    require(len(set(pool)) == len(pool) and all(len(h) == 9 and all(type(x) is int for x in h)
                                               for h in pool), "invalid single-word forms")
    cases = saved["cases"]
    regions = json.loads((HERE/"regions.json").read_text())
    require(regions == check_partition(cases), "cell inventory disagrees")
    controls(cases)
    count = 0
    for case in cases:
        count += check_case(case, pool, raw)
    print(f"Verified {len(cases)} all-state cells, {len(regions)} region records and {count} rotated forbidden subsets.", flush=True)


if __name__ == "__main__":
    main()
