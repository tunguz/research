#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier (Python 3.9+ stdlib ONLY, zero
floats) for Round 8 `real_zsqrt2_all_state_bundle_r8` all-state certificates.

Independently checks every entry using distinct algorithms from `verify_zsqrt2_r8.py`:
  1. Reversed-axis orthogonal plane bases `(u, v)` in `Z[sqrt(2)]^3` (`e2, e1, e0`).
  2. Explicit 3x3 symmetric matrix multiplication for `u^T H u`, `u^T H v` in `Z[sqrt(2)]`.
  3. Exact sign check via norm/conjugate test in `Z[sqrt(2)]` (pure Python `int`).
  4. TWO independent exact 3x3 PD algorithms on every dual sum `M in Z^6`:
     - Exact fraction-free 3x3 integer Bareiss elimination (with zero-remainder check), AND
     - Reverse-pivot (`2 -> 1 -> 0`) exact `fractions.Fraction` `LDL^T` factorization.
  5. Augmenting-path (Kuhn) bipartite matching for `P`-node bin-subset verification.
  6. Strict `type(x) is int`, duplicate JSON key rejection, `NaN`/`Infinity` rejection,
     `-O` / `PYTHONOPTIMIZE=1` rejection, explicit `K == floor(44 / m)` (4 <= m <= 11),
     unreferenced prune rejection, and global cross-shard entry name uniqueness.

Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE):
  python3 -B independent_verify_zsqrt2_r8.py certs/flagships_zsqrt2_r8.json.gz
"""
import gzip
import json
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path


def _chk(cond, msg):
    if not cond:
        raise ValueError(msg)


def _is_int(x):
    return type(x) is int


def _is_h6(h):
    return isinstance(h, list) and len(h) == 6 and all(_is_int(x) for x in h)


def _nodup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"duplicate JSON key: {k!r}")
        d[k] = v
    return d


def _noconst(tok):
    raise ValueError(f"forbidden JSON constant: {tok!r}")


def _load(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as f:
            return json.load(f, object_pairs_hook=_nodup, parse_constant=_noconst)
    return json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=_nodup, parse_constant=_noconst)


# ---- Exact Q(sqrt(2)) / Z[sqrt(2)] field operations ----
def f_mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def f_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def f_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def z_nonneg(x):
    """Exact sign test: a + b*sqrt(2) >= 0 via trace (2a) and norm (a^2 - 2b^2)."""
    a, b = x
    if a == 0 and b == 0:
        return True
    norm = a * a - 2 * b * b
    if norm > 0:
        return a > 0
    return b > 0


def dot3(u, v):
    return f_add(f_add(f_mul(u[0], v[0]), f_mul(u[1], v[1])), f_mul(u[2], v[2]))


def cross3(u, v):
    return (
        f_sub(f_mul(u[1], v[2]), f_mul(u[2], v[1])),
        f_sub(f_mul(u[2], v[0]), f_mul(u[0], v[2])),
        f_sub(f_mul(u[0], v[1]), f_mul(u[1], v[0])),
    )


def zero3(v):
    return v == ((0, 0), (0, 0), (0, 0))


def mat_from_h6(h):
    h00, h11, h22, h01, h02, h12 = h
    return ((h00, h01, h02), (h01, h11, h12), (h02, h12, h22))


def bilinear_mat(u, M, v):
    """Explicit 3x3 matrix form u^T M v in Z[sqrt(2)] for integer symmetric M."""
    sa = 0; sb = 0
    for i in range(3):
        ui0, ui1 = u[i]
        row = M[i]
        for j in range(3):
            mij = row[j]
            if mij == 0:
                continue
            vj0, vj1 = v[j]
            sa += mij * (ui0 * vj0 + 2 * ui1 * vj1)
            sb += mij * (ui0 * vj1 + ui1 * vj0)
    return (sa, sb)


def plane_psd_mat(u, v, M):
    a = bilinear_mat(u, M, u)
    if not z_nonneg(a):
        return False
    b = bilinear_mat(v, M, v)
    if not z_nonneg(b):
        return False
    c = bilinear_mat(u, M, v)
    return z_nonneg(f_sub(f_mul(a, b), f_mul(c, c)))


def pd_bareiss_3x3(h):
    """Exact fraction-free 3x3 integer Bareiss elimination with zero-remainder assertion."""
    h00, h11, h22, h01, h02, h12 = h
    A = [[h00, h01, h02], [h01, h11, h12], [h02, h12, h22]]
    prev = 1
    for k in range(3):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, 3):
            for j in range(k + 1, 3):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                _chk(num % prev == 0, "Bareiss non-exact division")
                A[i][j] = num // prev
        prev = piv
    return True


def pd_rev_ldlt_frac(h):
    """Exact reverse-order (pivot 2 -> 1 -> 0) Fraction LDL^T factorization."""
    h00, h11, h22, h01, h02, h12 = (Fraction(x) for x in h)
    # Reverse permutation [2, 1, 0]
    a00, a11, a22 = h22, h11, h00
    a01, a02, a12 = h12, h02, h01
    if a00 <= 0:
        return False
    l10 = a01 / a00
    l20 = a02 / a00
    d1 = a11 - l10 * a01
    if d1 <= 0:
        return False
    s21 = a12 - l20 * a01
    l21 = s21 / d1
    d2 = a22 - l20 * a02 - l21 * s21
    return d2 > 0


def is_pd_dual(h):
    r1 = pd_bareiss_3x3(h)
    r2 = pd_rev_ldlt_frac(h)
    _chk(r1 == r2, "Bareiss vs reverse LDL^T disagreement")
    return r1


def kuhn_match(pmasks, bins):
    """Augmenting-path bipartite matching: injective f: pmasks -> bins with bins[f(i)] <= pmasks[i]."""
    k = len(pmasks); nb = len(bins)
    if k > nb:
        return False
    adj = [[r for r in range(nb) if (bins[r] & ~pm) == 0] for pm in pmasks]
    match_r = [-1] * nb

    def dfs(u, vis):
        for r in adj[u]:
            if vis[r]:
                continue
            vis[r] = True
            if match_r[r] == -1 or dfs(match_r[r], vis):
                match_r[r] = u
                return True
        return False

    for u in range(k):
        if not dfs(u, [False] * nb):
            return False
    return True


def build_geo_indep(settings_raw, weights_raw=None, need_lines=True):
    _chk(isinstance(settings_raw, list) and len(settings_raw) >= 1, "empty settings")
    rays = []
    sridx = []
    for si, s in enumerate(settings_raw):
        _chk(isinstance(s, list) and len(s) >= 3, f"setting {si} < 3 outcomes")
        vecs = []; rids = []
        for raw in s:
            _chk(isinstance(raw, list) and len(raw) == 3
                 and all(isinstance(c, list) and len(c) == 2 and _is_int(c[0]) and _is_int(c[1]) for c in raw),
                 "bad Z[sqrt(2)] vector")
            v = tuple((c[0], c[1]) for c in raw)
            _chk(not zero3(v), "zero vector")
            vecs.append(v)
            hit = None
            for idx, r in enumerate(rays):
                if zero3(cross3(v, r)):
                    hit = idx; break
            if hit is None:
                hit = len(rays); rays.append(v)
            rids.append(hit)
        _chk(len(set(rids)) == len(rids), f"setting {si} duplicate rays")
        if weights_raw is None:
            _chk(len(vecs) == 3, "unweighted setting must have 3 outcomes")
            _chk(dot3(vecs[0], vecs[1]) == (0, 0) and dot3(vecs[0], vecs[2]) == (0, 0)
                 and dot3(vecs[1], vecs[2]) == (0, 0), "non-orthogonal basis")
            wts = [Fraction(1)] * 3
        else:
            _chk(isinstance(weights_raw, list) and len(weights_raw) == len(settings_raw), "weights len")
            ws = weights_raw[si]
            _chk(isinstance(ws, list) and len(ws) == len(vecs), "setting weights len")
            wts = []
            for wp in ws:
                _chk(isinstance(wp, list) and len(wp) == 2 and _is_int(wp[0]) and _is_int(wp[1])
                     and wp[0] > 0 and wp[1] > 0, "bad weight")
                wts.append(Fraction(wp[0], wp[1]))
        # Exact Q(sqrt(2)) completeness
        for r_i in range(3):
            for c_i in range(3):
                sa = Fraction(0); sb = Fraction(0)
                for wt, v in zip(wts, vecs):
                    na, nb_ = dot3(v, v)
                    dn = na * na - 2 * nb_ * nb_
                    _chk(dn != 0 and z_nonneg((na, nb_)), "bad norm")
                    pa, pb = f_mul(v[r_i], v[c_i])
                    sa += wt * Fraction(pa * na - 2 * pb * nb_, dn)
                    sb += wt * Fraction(pb * na - pa * nb_, dn)
                _chk(sa == (1 if r_i == c_i else 0) and sb == 0, f"setting {si} completeness fail")
        sridx.append(tuple(rids))

    # Reversed-axis plane bases (e2, e1, e0) -> u = r x e, v = r x u (orthogonal pair in r^perp!)
    rev_axes = (((0, 0), (0, 0), (1, 0)), ((0, 0), (1, 0), (0, 0)), ((1, 0), (0, 0), (0, 0)))
    planes = []
    for r in rays:
        u = None
        for ax in rev_axes:
            c = cross3(r, ax)
            if not zero3(c):
                u = c; break
        _chk(u is not None, "zero ray")
        v = cross3(r, u)
        _chk(dot3(r, u) == (0, 0) and dot3(r, v) == (0, 0) and dot3(u, v) == (0, 0) and not zero3(v), "bad plane")
        planes.append((u, v))

    lines = []; linc = []
    if need_lines:
        nr = len(rays)
        for i in range(nr):
            for j in range(i + 1, nr):
                u = cross3(rays[i], rays[j])
                _chk(not zero3(u), "parallel rays")
                if not any(zero3(cross3(u, p)) for p in lines):
                    lines.append(u)
                    bm = 0
                    for k, rk in enumerate(rays):
                        if dot3(u, rk) == (0, 0):
                            bm |= 1 << k
                    _chk(bin(bm).count("1") >= 2, "line < 2 inc")
                    linc.append(bm)
    return rays, sridx, lines, linc, planes


def verify_entry_indep(ent):
    base_keys = {"name", "library", "m", "K", "settings_z2", "proof"}
    _chk(isinstance(ent, dict) and set(ent.keys()) in (base_keys, base_keys | {"weights"}), "bad entry keys")
    m, K = ent["m"], ent["K"]
    _chk(_is_int(m) and 4 <= m <= 11 and len(ent["settings_z2"]) == m, "bad m")
    _chk(_is_int(K) and K == 44 // m, f"K={K} != floor(44/{m})")
    pr = ent["proof"]
    _chk(isinstance(pr, dict) and "type" in pr, "bad proof")
    pt = pr["type"]
    rays, sridx, lines, linc, planes = build_geo_indep(ent["settings_z2"], ent.get("weights"), need_lines=(pt != "empty_W"))
    nr = len(rays); nl = len(lines)

    def chk_w(w):
        _chk(isinstance(w, list) and len(w) == m, "bad word len")
        for o, s in zip(w, sridx):
            _chk(_is_int(o) and 0 <= o < len(s), "bad outcome")

    if pt == "empty_W":
        _chk(set(pr.keys()) == {"type", "cuts"} and isinstance(pr["cuts"], list) and len(pr["cuts"]) >= 1, "bad empty_W")
        Msum = [0] * 6
        for w, hi in pr["cuts"]:
            chk_w(w); _chk(_is_h6(hi), "bad H")
            Hm = mat_from_h6(hi)
            for o, s in zip(w, sridx):
                u, v = planes[s[o]]
                _chk(plane_psd_mat(u, v, Hm), "cut plane not PSD")
            for k in range(6): Msum[k] -= hi[k]
        _chk(is_pd_dual(Msum), "empty_W not PD")
        return pt, 0, 0, 0

    if pt == "clique":
        _chk(set(pr.keys()) == {"type", "K", "words", "cuts", "pairs"} and _is_int(pr["K"]) and pr["K"] == K, "bad clique")
        ws = pr["words"]; _chk(isinstance(ws, list) and len(ws) == K + 1, "bad clique words")
        sw = set(); rms = []
        for w in ws:
            chk_w(w); tw = tuple(w); _chk(tw not in sw, "dup word"); sw.add(tw)
            rm = 0
            for o, s in zip(tw, sridx): rm |= 1 << s[o]
            rms.append(rm)
        _chk(isinstance(pr["cuts"], list), "bad cuts")
        cut_H = []
        for item in pr["cuts"]:
            _chk(isinstance(item, list) and len(item) == 2, "bad cut")
            w, hi = item; chk_w(w); _chk(_is_h6(hi), "bad cut H")
            Hm = mat_from_h6(hi)
            for o, s in zip(w, sridx):
                u, v = planes[s[o]]; _chk(plane_psd_mat(u, v, Hm), "cut plane not PSD")
            cut_H.append(hi)
        pairs = pr["pairs"]; _chk(isinstance(pairs, list) and len(pairs) == K * (K + 1) // 2, "bad pairs")
        sp = set()
        for item in pairs:
            _chk(isinstance(item, list) and len(item) == 4, "bad pair")
            i, j, hi, cp = item
            _chk(_is_int(i) and _is_int(j) and 0 <= i < j <= K and (i, j) not in sp, "bad pair idx"); sp.add((i, j))
            _chk(_is_h6(hi), "bad pair H"); Hm = mat_from_h6(hi)
            ri, rj = rms[i], rms[j]
            for lv, inc in zip(lines, linc):
                if (inc & ri) and (inc & rj):
                    _chk(z_nonneg(bilinear_mat(lv, Hm, lv)), "pair line < 0")
            sh = ri & rj
            while sh:
                lb = sh & -sh; u, v = planes[lb.bit_length() - 1]
                _chk(plane_psd_mat(u, v, Hm), "pair plane not PSD"); sh ^= lb
            Msum = [-x for x in hi]; sc = set()
            _chk(isinstance(cp, list), "bad cp")
            for pc in cp:
                _chk(isinstance(pc, list) and len(pc) == 2, "bad pc")
                ci, cc = pc
                _chk(_is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and _is_int(cc) and cc > 0, "bad cut ref")
                sc.add(ci)
                for k in range(6): Msum[k] -= cc * cut_H[ci][k]
            _chk(is_pd_dual(Msum), "pair M not PD")
        return pt, 0, 0, 0

    if pt == "tree":
        _chk(set(pr.keys()) == {"type", "K", "words", "cuts", "prunes", "tree"}
             and _is_int(pr["K"]) and pr["K"] == K, "bad tree keys/K")
        ws = pr["words"]; _chk(isinstance(ws, list) and len(ws) >= 1, "empty words")
        sw = set(); welig = []
        for w in ws:
            chk_w(w); tw = tuple(w); _chk(tw not in sw, "dup word"); sw.add(tw)
            rm = 0
            for o, s in zip(tw, sridx): rm |= 1 << s[o]
            em = rm << nl
            for li, inc in enumerate(linc):
                if inc & rm: em |= 1 << li
            welig.append(em)
        _chk(isinstance(pr["cuts"], list), "bad cuts")
        cut_H = []
        for item in pr["cuts"]:
            _chk(isinstance(item, list) and len(item) == 2, "bad cut")
            w, hi = item; chk_w(w); _chk(_is_h6(hi), "bad cut H")
            Hm = mat_from_h6(hi)
            for o, s in zip(w, sridx):
                u, v = planes[s[o]]; _chk(plane_psd_mat(u, v, Hm), "cut plane not PSD")
            cut_H.append(hi)
        prunes = pr["prunes"]; _chk(isinstance(prunes, list) and len(prunes) >= 1, "empty prunes")
        pmasks = []; base_M = []; h_ok = {}
        full_rng = 1 << (nl + nr)
        for pid, p in enumerate(prunes):
            _chk(isinstance(p, list) and len(p) == 3, "bad prune")
            mks, Hs, cp = p
            _chk(isinstance(mks, list) and 0 <= len(mks) <= K and isinstance(Hs, list)
                 and len(Hs) == len(mks) and isinstance(cp, list), "bad prune lens")
            Ms = [0] * 6
            for mk, hi in zip(mks, Hs):
                _chk(_is_h6(hi) and _is_int(mk) and 0 <= mk < full_rng, "bad mk/H")
                ht = tuple(hi); known = h_ok.get(ht, 0); rem = mk & ~known
                if rem:
                    Hm = mat_from_h6(hi)
                    xl = rem & ((1 << nl) - 1)
                    while xl:
                        lb = xl & -xl; lv = lines[lb.bit_length() - 1]
                        _chk(z_nonneg(bilinear_mat(lv, Hm, lv)), f"prune {pid} line < 0")
                        xl ^= lb
                    xp = rem >> nl
                    while xp:
                        lb = xp & -xp; u, v = planes[lb.bit_length() - 1]
                        _chk(plane_psd_mat(u, v, Hm), f"prune {pid} plane not PSD")
                        xp ^= lb
                    h_ok[ht] = known | rem
                for k in range(6): Ms[k] -= hi[k]
            sc = set()
            for pc in cp:
                _chk(isinstance(pc, list) and len(pc) == 2, "bad pc")
                ci, cc = pc
                _chk(_is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and _is_int(cc) and cc > 0, "bad cut ref")
                sc.add(ci)
                for k in range(6): Ms[k] -= cc * cut_H[ci][k]
            pmasks.append(mks); base_M.append(Ms)

        nw = len(ws); used_p = set(); base_ok = set()
        stk = [(pr["tree"], 0, (), ())]
        nodes = nG = mgd = 0
        while stk:
            nd, pl, bins, gs = stk.pop(); nodes += 1
            _chk(isinstance(nd, list) and len(nd) >= 2, "bad node")
            tg = nd[0]
            if tg == "P":
                _chk(len(nd) in (2, 3) and _is_int(nd[1]) and 0 <= nd[1] < len(pmasks), "bad P")
                pid = nd[1]; used_p.add(pid)
                if pmasks[pid]:
                    _chk(len(bins) >= 1 and kuhn_match(pmasks[pid], bins), f"P {pid} match fail")
                if len(nd) == 2:
                    if pid not in base_ok:
                        _chk(is_pd_dual(base_M[pid]), f"P {pid} not PD")
                        base_ok.add(pid)
                else:
                    gp = nd[2]; _chk(isinstance(gp, list) and len(gp) >= 1, "bad gp")
                    Ms = list(base_M[pid]); sg = set()
                    for gi_it in gp:
                        _chk(isinstance(gi_it, list) and len(gi_it) == 2, "bad gp item")
                        gi, gc = gi_it
                        _chk(_is_int(gi) and 0 <= gi < len(gs) and gi not in sg and _is_int(gc) and gc > 0, "bad gi/gc")
                        sg.add(gi)
                        gh = gs[gi]
                        for k in range(6): Ms[k] -= gc * gh[k]
                    _chk(is_pd_dual(Ms), f"P {pid} g-split not PD")
            elif tg == "G":
                _chk(len(nd) == 4, "bad G")
                _, L, ls, rs = nd
                _chk(_is_h6(L) and any(x != 0 for x in L), "bad G L")
                nG += 1; mgd = max(mgd, len(gs) + 1)
                stk.append((rs, pl, bins, gs + ([-x for x in L],)))
                stk.append((ls, pl, bins, gs + (L,)))
            elif tg == "F":
                _chk(len(nd) == 4, "bad F")
                _, wi, r, sub = nd
                _chk(_is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad F wi")
                _chk(_is_int(r) and 0 <= r < len(bins) and (bins[r] & ~welig[wi]) == 0, "bad F bin")
                stk.append((sub, pl | (1 << wi), bins, gs))
            elif tg == "B":
                _chk(len(nd) == 3 and isinstance(nd[2], list), "bad B")
                _, wi, subs = nd
                _chk(_is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad B wi")
                nb = len(bins); _chk(len(subs) == nb + (1 if nb < K else 0), "bad B children")
                ew = welig[wi]; npl = pl | (1 << wi)
                if nb < K:
                    stk.append((subs[nb], npl, bins + (ew,), gs))
                for r in range(nb - 1, -1, -1):
                    stk.append((subs[r], npl, bins[:r] + (bins[r] & ew,) + bins[r + 1:], gs))
            else:
                raise ValueError(f"unknown tag: {tg}")
        _chk(len(used_p) == len(prunes), "unreferenced prunes")
        return pt, nodes, nG, mgd
    raise ValueError(f"unknown proof type: {pt}")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE).")
    paths = sys.argv[1:]
    _chk(len(paths) >= 1, "supply at least one bundle path")
    t_all = time.time(); seen = set()
    for p in paths:
        t0 = time.time()
        d = _load(p)
        _chk(isinstance(d, dict) and set(d.keys()) == {"kind", "entries"}
             and d["kind"] == "real_zsqrt2_all_state_bundle_r8"
             and isinstance(d["entries"], list) and len(d["entries"]) >= 1, "bad bundle header")
        tc = Counter(); tot_nd = tot_ng = mgd = 0
        for ent in d["entries"]:
            _chk(isinstance(ent, dict), "entry not dict")
            nm = ent.get("name"); lib = ent.get("library")
            _chk(isinstance(nm, str) and len(nm) >= 1 and nm not in seen, f"bad/dup name: {nm}")
            _chk(isinstance(lib, str) and len(lib) >= 1, f"bad library: {lib!r}")
            seen.add(nm)
            pt, nd, ng, gd = verify_entry_indep(ent)
            tc[pt] += 1; tot_nd += nd; tot_ng += ng; mgd = max(mgd, gd)
        print(f"INDEP Z[sqrt(2)] (Bareiss + rev LDL^T) OK {Path(p).name}: "
              f"entries={len(d['entries'])} types={dict(sorted(tc.items()))} "
              f"nodes={tot_nd} G_splits={tot_ng} max_gd={mgd} ({time.time()-t0:.2f}s)")
    print(f"ALL {len(paths)} Z[sqrt(2)] BUNDLES INDEPENDENTLY VERIFIED ({time.time()-t_all:.2f}s)")


if __name__ == "__main__":
    main()
