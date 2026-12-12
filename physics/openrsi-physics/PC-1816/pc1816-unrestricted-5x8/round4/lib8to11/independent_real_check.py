#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier (Python 3.9+ stdlib only,
exact Fraction LDL^T factorization) for all real integer certificates in
round4/lib8to11/certs/.

Cross-checks verify_real_exact.py with completely separate implementations:
  - Explicit 3x3 matrix multiplication v^T H v and U^T H U using Fraction.
  - Exact rational LDL^T check for strict positive definiteness M > 0 (instead
    of Sylvester's 6-term determinant formula).
  - Independent construction of real2 bases from {-2,-1,0,1,2}^3 and direct
    reading of followup/real-analogue-game.json.
  - Direct exhaustive verification of all 1,259,712 words of reversed real 5x11.
  - No Voronoi/symmetry cuts accepted (every real cert uses pure single-word cuts).
"""
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def fail(msg):
    raise ValueError(msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def mat_from_6(h):
    check(isinstance(h, list) and len(h) == 6 and all(type(x) is int for x in h), "not Z^6")
    a, b, c, d, e, f = (Fraction(x) for x in h)
    return [[a, d, e], [d, b, f], [e, f, c]]


def mv(M, v):
    return [M[r][0]*v[0] + M[r][1]*v[1] + M[r][2]*v[2] for r in range(3)]


def vmv(u, M, v):
    w = mv(M, v)
    return u[0]*w[0] + u[1]*w[1] + u[2]*w[2]


def ldlt_strict_pd(M):
    """Exact 3x3 symmetric LDL^T pivot check: all 3 pivots strictly positive."""
    d0 = M[0][0]
    if d0 <= 0:
        return False
    l10 = M[1][0] / d0
    l20 = M[2][0] / d0
    d1 = M[1][1] - l10 * l10 * d0
    if d1 <= 0:
        return False
    l21 = (M[2][1] - l20 * l10 * d0) / d1
    d2 = M[2][2] - l20 * l20 * d0 - l21 * l21 * d1
    return d2 > 0


def psd_2x2_plane(M, u, v):
    p = vmv(u, M, u)
    q = vmv(v, M, v)
    r = vmv(u, M, v)
    if p < 0 or q < 0:
        return False
    if p == 0:
        return r == 0
    return q - (r * r) / p >= 0


def norm_int_ray(v):
    check(len(v) == 3 and all(type(x) is int for x in v), "bad int vec")
    g = math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    check(g > 0, "zero ray")
    w = (v[0] // g, v[1] // g, v[2] // g)
    for c in w:
        if c:
            return (-w[0], -w[1], -w[2]) if c < 0 else w
    fail("zero ray")


def xprod(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def iprod(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def span_perp(a):
    # Pick two non-parallel vectors in a^perp (different strategy from verify_real_exact.py)
    cands = []
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        c = xprod(a, e)
        if c != (0, 0, 0):
            rc = norm_int_ray(c)
            if not any(xprod(rc, prev) == (0, 0, 0) for prev in cands):
                cands.append(rc)
    check(len(cands) >= 2, "failed to span plane")
    u, v = cands[0], cands[1]
    check(iprod(a, u) == 0 and iprod(a, v) == 0 and xprod(u, v) != (0, 0, 0), "bad perp basis")
    return u, v


def real2_exact():
    rays, seen = [], set()
    for v in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if v == (0, 0, 0):
            continue
        rv = norm_int_ray(v)
        if rv not in seen:
            seen.add(rv)
            rays.append(rv)
    check(len(rays) == 49, "real2 != 49 rays")
    bases = [(i, j, k)
             for i in range(49)
             for j in range(i + 1, 49) if iprod(rays[i], rays[j]) == 0
             for k in range(j + 1, 49) if iprod(rays[i], rays[k]) == 0 and iprod(rays[j], rays[k]) == 0]
    check(len(bases) == 26, "real2 != 26 bases")
    return rays, bases


def verify_tree_indep(int_rays, sridx, proof):
    check(isinstance(proof, dict) and set(proof.keys()) == {"K", "words", "cuts", "prunes", "tree"},
          "unexpected proof keys")
    K = proof["K"]
    check(type(K) is int and K >= 1, "bad K")
    nr = len(int_rays)
    lines, lmap = [], {}
    for i, j in itertools.combinations(range(nr), 2):
        c = xprod(int_rays[i], int_rays[j])
        check(c != (0, 0, 0), "parallel rays")
        rc = norm_int_ray(c)
        if rc not in lmap:
            lmap[rc] = len(lines)
            lines.append(rc)
    nl = len(lines)
    planes = [span_perp(r) for r in int_rays]
    line_inc = [frozenset(r for r in range(nr) if iprod(lv, int_rays[r]) == 0) for lv in lines]

    words = proof["words"]
    check(len(words) >= 1 and len({tuple(w) for w in words}) == len(words), "bad/dup words")
    w_elig = []
    for w in words:
        check(len(w) == len(sridx) and all(type(o) is int and 0 <= o < len(sridx[x]) for x, o in enumerate(w)), "bad word")
        rs = {sridx[x][o] for x, o in enumerate(w)}
        em = 0
        for li, inc in enumerate(line_inc):
            if inc & rs:
                em |= 1 << li
        for r in rs:
            em |= 1 << (nl + r)
        w_elig.append(em)

    cut_mats = []
    for ci, c in enumerate(proof["cuts"]):
        w = c["word"]
        check(len(w) == len(sridx) and all(type(o) is int and 0 <= o < len(sridx[x]) for x, o in enumerate(w)), "bad cut w")
        M = mat_from_6(c["H"])
        for x, o in enumerate(w):
            u, v = planes[sridx[x][o]]
            check(psd_2x2_plane(M, u, v), f"cut {ci} not PSD")
        cut_mats.append(M)

    pmasks = []
    full_range = 1 << (nl + nr)
    for pid, p in enumerate(proof["prunes"]):
        ms, Hs, cp = p["masks"], p["Hs"], p["cuts"]
        check(1 <= len(ms) <= K and len(Hs) == len(ms), f"prune {pid} len")
        Msum = [[Fraction(0)] * 3 for _ in range(3)]
        for mk, h in zip(ms, Hs):
            check(type(mk) is int and 0 <= mk < full_range, f"prune {pid} mask range")
            Hm = mat_from_6(h)
            for li in range(nl):
                if (mk >> li) & 1:
                    check(vmv(lines[li], Hm, lines[li]) >= 0, f"prune {pid} line {li}")
            for pi in range(nr):
                if (mk >> (nl + pi)) & 1:
                    u, v = planes[pi]
                    check(psd_2x2_plane(Hm, u, v), f"prune {pid} plane {pi}")
            for r in range(3):
                for c in range(3):
                    Msum[r][c] -= Hm[r][c]
        used_c = set()
        for ci, coeff in cp:
            check(type(ci) is int and 0 <= ci < len(cut_mats) and ci not in used_c, f"prune {pid} ci")
            check(type(coeff) is int and coeff > 0, f"prune {pid} coeff")
            used_c.add(ci)
            cm = cut_mats[ci]
            for r in range(3):
                for c in range(3):
                    Msum[r][c] -= coeff * cm[r][c]
        check(ldlt_strict_pd(Msum), f"prune {pid} failed exact Fraction LDL^T")
        pmasks.append(ms)

    def can_match(pms, bins):
        if len(pms) > len(bins):
            return False
        for perm in itertools.permutations(range(len(bins)), len(pms)):
            if all((bins[perm[i]] & ~pms[i]) == 0 for i in range(len(pms))):
                return True
        return False

    nw = len(words)
    stk = [(proof["tree"], set(), ())]
    cnt = 0
    while stk:
        node, placed, bins = stk.pop()
        check(isinstance(node, list) and len(node) >= 2, "bad tree node")
        cnt += 1
        tag = node[0]
        if tag == "P":
            check(len(node) == 2 and type(node[1]) is int and 0 <= node[1] < len(pmasks), "P bad id")
            check(can_match(pmasks[node[1]], bins), "P fail")
        elif tag == "F":
            check(len(node) == 4, "F bad len")
            _, wi, r, sub = node
            check(type(wi) is int and 0 <= wi < nw and wi not in placed, "F bad wi")
            check(type(r) is int and 0 <= r < len(bins), "F bad bin")
            check((bins[r] & ~w_elig[wi]) == 0, "F subset fail")
            stk.append((sub, placed | {wi}, bins))
        elif tag == "B":
            check(len(node) == 3 and isinstance(node[2], list), "B bad len")
            _, wi, subs = node
            check(type(wi) is int and 0 <= wi < nw and wi not in placed, "B dup/range")
            nb = len(bins)
            check(len(subs) == nb + (1 if nb < K else 0), "B child count")
            ew = w_elig[wi]
            np_s = placed | {wi}
            for r in range(nb):
                stk.append((subs[r], np_s, bins[:r] + (bins[r] & ew,) + bins[r + 1:]))
            if nb < K:
                stk.append((subs[nb], np_s, bins + (ew,)))
        else:
            fail(f"bad tag {tag}")
    return cnt, len(pmasks), len(cut_mats)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    # Quick exact LDL^T boundary sanity checks (singular matrices must be rejected)
    check(not ldlt_strict_pd(mat_from_6([0, 1, 1, 0, 0, 0])), "d0=0 accepted")
    check(not ldlt_strict_pd(mat_from_6([1, 1, 1, 1, 0, 0])), "d1=0 accepted")
    check(not ldlt_strict_pd(mat_from_6([1, 1, 0, 0, 0, 0])), "d2=0 accepted")
    check(ldlt_strict_pd(mat_from_6([2, 2, 2, 1, 0, 0])), "PD rejected")
    t_all = time.time()
    r2_rays, r2_bases = real2_exact()
    for path in sys.argv[1:]:
        t0 = time.time()
        cert = json.loads(Path(path).read_text())
        if cert["kind"] == "reversed_real_5x11":
            game = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
            check(len(game["alice"]) == 5 and len(game["bob"]) == 11, "bad setting counts")
            # Independent POVM completeness check over Fraction
            for side in ("alice", "bob"):
                for s in game[side]:
                    for r in range(3):
                        for c in range(3):
                            sm = sum(Fraction(o["weight"][0], o["weight"][1]) * o["vector"][r] * o["vector"][c] for o in s)
                            check(sm == (1 if r == c else 0), f"{side} incomplete")
                    for o in s:
                        wn, wd = o["weight"]
                        check(type(wn) is int and type(wd) is int and wn > 0 and wd > 0, "bad weight")
                        norm_int_ray(o["vector"])
            int_rays, r2i, sridx = [], {}, []
            for s in game["bob"]:
                cur = []
                for o in s:
                    rv = norm_int_ray(o["vector"])
                    if rv not in r2i:
                        r2i[rv] = len(int_rays); int_rays.append(rv)
                    cur.append(r2i[rv])
                sridx.append(tuple(cur))
            # Independent exact 1,259,712-word upper-bound witness check (Alice's 5 bases cover all Bob words)
            for ab in game["alice"]:
                check(len(ab) == 3, "Alice setting != 3 outcomes")
                for u, v in itertools.combinations((tuple(o["vector"]) for o in ab), 2):
                    check(iprod(u, v) == 0, "Alice basis not orthogonal")
            a_orth = [
                tuple(sum((1 << ri) for ri, rv in enumerate(int_rays) if iprod(tuple(o["vector"]), rv) == 0) for o in ab)
                for ab in game["alice"]
            ]
            tot_w = 0
            for w9 in itertools.product(range(3), repeat=9):
                m9 = 0
                for x, o in enumerate(w9):
                    m9 |= 1 << sridx[x][o]
                if any((m9 & a) and (m9 & b) and (m9 & c) for a, b, c in a_orth):
                    tot_w += 64
                else:
                    for r9 in sridx[9]:
                        for r10 in sridx[10]:
                            m11 = m9 | (1 << r9) | (1 << r10)
                            check(any((m11 & a) and (m11 & b) and (m11 & c) for a, b, c in a_orth), "uncovered word!")
                            tot_w += 1
            check(tot_w == 1259712, "wrong word total")
            # Check 5-clique at I/3 with Fraction matrices
            lines, lmap = [], {}
            for i, j in itertools.combinations(range(len(int_rays)), 2):
                rc = norm_int_ray(xprod(int_rays[i], int_rays[j]))
                if rc not in lmap:
                    lmap[rc] = len(lines); lines.append(rc)
            planes = [span_perp(r) for r in int_rays]
            w5 = cert["at_I_5clique"]["words"]
            check(isinstance(w5, list) and len(w5) == 5 and len({tuple(w) for w in w5}) == 5, "5-clique words")
            for w in w5:
                check(isinstance(w, list) and len(w) == 11
                      and all(type(o) is int and 0 <= o < len(sridx[x]) for x, o in enumerate(w)), "bad 5-clique word")
            rs5 = [{sridx[x][o] for x, o in enumerate(w)} for w in w5]
            seen_p = set()
            for p in cert["at_I_5clique"]["pairs"]:
                i, j = p["i"], p["j"]
                check(type(i) is int and type(j) is int and 0 <= i < j < 5 and (i, j) not in seen_p, "bad pair")
                seen_p.add((i, j))
                Hm = mat_from_6(p["H"])
                check(Hm[0][0] + Hm[1][1] + Hm[2][2] < 0, "trace >= 0")
                for lv in lines:
                    if any(iprod(lv, int_rays[r]) == 0 for r in rs5[i]) and any(iprod(lv, int_rays[r]) == 0 for r in rs5[j]):
                        check(vmv(lv, Hm, lv) >= 0, "pair line < 0")
                for r in rs5[i] & rs5[j]:
                    u, v = planes[r]
                    check(psd_2x2_plane(Hm, u, v), "pair plane not PSD")
            check(len(seen_p) == 10, "missing pair")
            nodes, npr, ncuts = verify_tree_indep(int_rays, sridx, cert["all_state_proof"])
            print(f"INDEP OK {Path(path).name}: 5-clique + all-state LDL^T (nodes={nodes}, prunes={npr}, cuts={ncuts}, {time.time()-t0:.3f}s)")
        elif cert["kind"] == "real2_projective":
            idx = cert["idx"]
            check(isinstance(idx, list) and len(idx) == len(set(idx))
                  and all(type(b) is int and 0 <= b < 26 for b in idx), "bad real2 idx")
            used = sorted({r for b in idx for r in r2_bases[b]})
            rmap = {r: i for i, r in enumerate(used)}
            int_rays = [r2_rays[r] for r in used]
            sridx = [tuple(rmap[r] for r in r2_bases[b]) for b in idx]
            for s in sridx:
                for u, v in itertools.combinations(s, 2):
                    check(iprod(int_rays[u], int_rays[v]) == 0, "basis not orthogonal")
            nodes, npr, ncuts = verify_tree_indep(int_rays, sridx, cert["all_state_proof"])
            print(f"INDEP OK {Path(path).name}: all-state LDL^T min>={cert['all_state_proof']['K']+1} (nodes={nodes}, prunes={npr}, cuts={ncuts}, {time.time()-t0:.3f}s)")
        else:
            fail("unknown kind")
    print(f"ALL {len(sys.argv)-1} CERTS INDEPENDENTLY VERIFIED in {time.time()-t_all:.2f}s")


if __name__ == "__main__":
    main()
