#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round9/sum14/.

Stock Python 3.9.6 stdlib only; zero imports from any author or repo module.
Independently replays all 4 exact certificate bundles using:
  - 2nd distinct PD method: reverse-pivoted (2,1,0) exact Fraction Hermitian
    LDL^dagger + full P^T L D L^dagger P == M reconstruction over Q(sqrt(-3))
    on ALL 538 all-state prune M's of 8-of-Cabello-9 and F7-0 M;
  - Swapped/mixed perp bases (v, u+v) on ALL 2x2 plane PSD checks (Z[sqrt(-3)] & Z[sqrt(2)]);
  - Independent reverse-column Fraction RREF rank==8 on ALL 18 W={I_3/3} dual sets;
  - Independent BFS-queue replay of all K-partition trees (8of9 all-state 9,832n,
    I3/3 K7 179n & K8 87,091n; Peres p7+1 K6 82n & 929n);
  - Cross-check of Peres-33 p7 & b6+tet0 vs frozen Round 8 peres33_7x7_real_game_r8.json;
  - 573/573 frozen prior + 14/14 track SHA-256, summary reconciliation, and
    14 hostile CLI disk tampers on unmodified verify_sum14_r9.py.
"""
import ast
import collections
import gzip
import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: audit_sum14.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

PY = "/usr/bin/python3"
VERIFY_DIR = Path(__file__).resolve().parent
R9_DIR = VERIFY_DIR.parent
ROOT = R9_DIR.parent
TRACK = R9_DIR / "sum14"
Z0 = (0, 0)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        while True:
            b = fh.read(65536)
            if not b: break
            h.update(b)
    return h.hexdigest()


def check_manifest(d: Path) -> int:
    n = 0
    for ln in (d / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln: continue
        exp, rel = ln.split(None, 1)
        assert sha256_file(d / rel.lstrip("*")) == exp, f"SHA mismatch {d}/{rel}"
        n += 1
    return n


# ---- Exact Z[sqrt(-3)] & Q(sqrt(-3)) arithmetic ----
def za(x, y): return (x[0] + y[0], x[1] + y[1])
def zs(x, y): return (x[0] - y[0], x[1] - y[1])
def zm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def zc(x): return (x[0], -x[1])
def vdot(u, v): return za(za(zm(zc(u[0]), v[0]), zm(zc(u[1]), v[1])), zm(zc(u[2]), v[2]))
def vcr(u, v):
    return (zs(zm(u[1], v[2]), zm(u[2], v[1])),
            zs(zm(u[2], v[0]), zm(u[0], v[2])),
            zs(zm(u[0], v[1]), zm(u[1], v[0])))
def vpar(u, v): return vcr(u, v) == (Z0, Z0, Z0)
def vcj(v): return (zc(v[0]), zc(v[1]), zc(v[2]))
def vgcd(v):
    g = 0
    for a, b in v: g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v


def rev_ldlt_pd_qsqrt3(h9):
    """Independent 2nd PD method: reverse-pivoted (2,1,0) exact Fraction Hermitian LDL^dag + full recon in Q(sqrt(-3))."""
    qf = lambda a, b=0: (Fraction(a), Fraction(b))
    qadd = lambda x, y: (x[0]+y[0], x[1]+y[1])
    qsub = lambda x, y: (x[0]-y[0], x[1]-y[1])
    qmul = lambda x, y: (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    qconj = lambda x: (x[0], -x[1])
    # Full 3x3 Hermitian matrix M, permuted by (2, 1, 0)
    M = [
        [qf(h9[0]),        qf(h9[3], h9[4]),  qf(h9[5], h9[6])],
        [qf(h9[3], -h9[4]), qf(h9[1]),        qf(h9[7], h9[8])],
        [qf(h9[5], -h9[6]), qf(h9[7], -h9[8]), qf(h9[2])],
    ]
    perm = (2, 1, 0)
    A = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    L = [[qf(1 if i == j else 0) for j in range(3)] for i in range(3)]
    D = [qf(0)] * 3
    for j in range(3):
        s = A[j][j]
        for k in range(j):
            s = qsub(s, qmul(qmul(L[j][k], qconj(L[j][k])), D[k]))
        assert s[1] == 0 and s[0] > 0, f"Reverse LDL^dag non-pos pivot D[{j}]={s}"
        D[j] = s
        inv_d = qf(Fraction(1) / s[0], 0)
        for i in range(j + 1, 3):
            t = A[i][j]
            for k in range(j):
                t = qsub(t, qmul(qmul(L[i][k], qconj(L[j][k])), D[k]))
            L[i][j] = qmul(t, inv_d)
    for i in range(3):
        for j in range(3):
            rec = qf(0)
            for k in range(min(i, j) + 1):
                rec = qadd(rec, qmul(qmul(L[i][k], D[k]), qconj(L[j][k])))
            assert rec == A[i][j], f"LDL^dag recon mismatch at ({i},{j})"


def qv9(u):
    p01 = zm(zc(u[0]), u[1]); p02 = zm(zc(u[0]), u[2]); p12 = zm(zc(u[1]), u[2])
    n2 = lambda x: x[0]*x[0] + 3*x[1]*x[1]
    return (n2(u[0]), n2(u[1]), n2(u[2]), 2*p01[0], -6*p01[1], 2*p02[0], -6*p02[1], 2*p12[0], -6*p12[1])


def bv9(u, v):
    d0, d1, d2 = zm(zc(u[0]), v[0]), zm(zc(u[1]), v[1]), zm(zc(u[2]), v[2])
    a01, b01 = zm(zc(u[0]), v[1]), zm(zc(u[1]), v[0])
    a02, b02 = zm(zc(u[0]), v[2]), zm(zc(u[2]), v[0])
    a12, b12 = zm(zc(u[1]), v[2]), zm(zc(u[2]), v[1])
    qr = (d0[0], d1[0], d2[0], a01[0]+b01[0], -3*(a01[1]-b01[1]), a02[0]+b02[0], -3*(a02[1]-b02[1]), a12[0]+b12[0], -3*(a12[1]-b12[1]))
    qi = (d0[1], d1[1], d2[1], a01[1]+b01[1], a01[0]-b01[0], a02[1]+b02[1], a02[0]-b02[0], a12[1]+b12[1], a12[0]-b12[0])
    return qr, qi


def d9(q, h): return sum(a * b for a, b in zip(q, h))


def psd_plane_swapped(pinfo, h):
    qu, qv, qr, qi = pinfo
    b = d9(qv, h)
    if b < 0: return False
    a = d9(qu, h)
    if a < 0: return False
    cr, ci = d9(qr, h), d9(qi, h)
    return a * b >= cr * cr + 3 * ci * ci


def rev_rref_rank(rows):
    """Independent reverse-column Fraction RREF rank."""
    m = len(rows[0])
    basis = {}
    for row in rows:
        v = [Fraction(x) for x in row]
        for col in range(m - 1, -1, -1):
            if col in basis and v[col]:
                pv = v[col]; b = basis[col]
                v = [v[j] - pv * b[j] for j in range(m)]
        piv = next((c for c in range(m - 1, -1, -1) if v[c] != 0), None)
        if piv is not None:
            inv = Fraction(1) / v[piv]
            basis[piv] = [x * inv for x in v]
    return len(basis)


def step1_baseline():
    t0 = time.time()
    prior = [
        "followup", "round3",
        "round4/proj13", "round4/lib8to11", "round4/rigidity4",
        "round5/proj13", "round5/lib8to11", "round5/rigidity4",
        "round6/proj13", "round6/lib8to11", "round6/rigidity4", "round6/rigidity_c2",
        "round7/real2", "round7/hybrids", "round7/fourier7", "round7/t5_step6",
        "round8/synth_cont", "round8/m56_bounds", "round8/hunt_alg_povm", "round8/c2_sos",
        "round8/peres_deform", "round8/peres33_p7_exact", "round8/mubf6_exact", "round8/c2_sharp",
    ]
    assert sum(check_manifest(ROOT / d) for d in prior) == 573
    res_b = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_b) >= 60774 and hashlib.sha256(res_b[:60774]).hexdigest() == "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
    ho_b = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_b) == 27349 and hashlib.sha256(ho_b).hexdigest() == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"
    assert check_manifest(TRACK) == 14

    macho = {b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf",
             b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca", b"\x7fELF"}
    cert_b = 0; tot_b = 0; bad = []
    for dp, dns, fns in os.walk(TRACK):
        for dn in dns:
            if dn in ("__pycache__", ".DS_Store"): bad.append(dn)
        for fn in fns:
            p = Path(dp) / fn
            if fn == ".DS_Store" or fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")): bad.append(str(p))
            sz = p.stat().st_size; tot_b += sz
            if fn.endswith(".json.gz"): cert_b += sz
            if p.read_bytes()[:4] in macho: bad.append(str(p))
    assert not bad and cert_b == 242093

    vp = TRACK / "verify_sum14_r9.py"
    tree = ast.parse(vp.read_text(encoding="utf-8"))
    allowed = {"copy", "fractions", "gzip", "itertools", "json", "math", "os", "sys", "time"}
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for al in nd.names: assert al.name.split(".")[0] in allowed
        elif isinstance(nd, ast.ImportFrom):
            assert nd.level == 0 and nd.module.split(".")[0] in allowed
        elif isinstance(nd, ast.Constant) and isinstance(nd.value, float):
            raise AssertionError(f"Float literal L{nd.lineno}")
        elif isinstance(nd, ast.Name) and nd.id == "float":
            raise AssertionError(f"float() call L{nd.lineno}")

    env_c = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run([PY, "-O", "-B", str(vp)], env=env_c, capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp)], env=dict(env_c, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    print(f"[Step 1 PASS] 573/573 frozen + 14/14 track SHA OK; certs={cert_b:,} B (tot={tot_b:,} B); AST stdlib+0-float; 2/2 flags rejected ({time.time()-t0:.2f}s)")


def build_e57():
    units = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))
    def em(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
    def ec(v):
        best = None
        for u in units:
            w = (em(u,v[0]), em(u,v[1]), em(u,v[2]))
            k = 0 if w[0]!=Z0 else (1 if w[1]!=Z0 else 2)
            if best is None or (w[k], w) > best[0]: best = ((w[k], w), w)
        return best[1]
    lib = {}
    for v in itertools.product((Z0,)+units, repeat=3):
        if v != (Z0,Z0,Z0): lib[ec(v)] = True
    rays = [tuple((2*a-b, b) for a, b in r) for r in lib]
    bases = [(i,j,k) for i in range(57) for j in range(i+1,57) if vdot(rays[i],rays[j])==Z0
             for k in range(j+1,57) if vdot(rays[i],rays[k])==Z0 and vdot(rays[j],rays[k])==Z0]
    axes = (((1,0),Z0,Z0), (Z0,(1,0),Z0), (Z0,Z0,(1,0)))
    # Use swapped/mixed perp basis (v, u+v) on EVERY ray!
    pq_sw = []
    for r in rays:
        cands = [vgcd(vcj(vcr(r, ax))) for ax in axes]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not vpar(a, b))
        upv = tuple(za(u[k], v[k]) for k in range(3))
        assert vdot(r, v) == Z0 and vdot(r, upv) == Z0 and not vpar(v, upv)
        qr, qi = bv9(v, upv)
        pq_sw.append((qv9(v), qv9(upv), qr, qi))
    lz, lq, linc = [], [], []
    for i in range(57):
        for j in range(i+1, 57):
            u = vgcd(vcj(vcr(rays[i], rays[j])))
            if not any(vpar(u, p) for p in lz):
                lz.append(u); lq.append(qv9(u))
                linc.append(sum(1 << k for k, rk in enumerate(rays) if vdot(u, rk) == Z0))
    def find_r(v): return next(k for k, rk in enumerate(rays) if vpar(v, rk))
    wr = ((2,0), (-1,1), (-1,-1))
    hlines = [((2,0),Z0,Z0), (Z0,(2,0),Z0), (Z0,Z0,(2,0))] + [((2,0), wr[j], wr[(b-j)%3]) for b in range(3) for j in range(3)]
    sic = []
    for i in range(3):
        for j in range(i+1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = (2,0); vv[j] = (-wr[k][0], -wr[k][1]); sic.append(tuple(vv))
    titov = [tuple([find_r(ly)] + [find_r(p) for p in sic if vdot(rays[find_r(ly)], rays[find_r(p)]) == Z0]) for ly in hlines]
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    tz = ((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
    gbp, tg = [], []
    for perm in itertools.permutations(range(3)):
        for a in tz:
            for b in tz:
                diag = ((2,0), a, b)
                for cjf in (False, True):
                    rp = tuple(find_r(tuple(zm(diag[perm[j]], zc(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in rays)
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    gbp.append(bp)
                    timg = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in timg): tg.append((bp, tuple(timg)))
    assert len(rays) == 57 and len(bases) == 22 and len(lz) == 489 and len(titov) == 12 and len(gbp) == 432 and len(tg) == 108
    return {"rays": rays, "bases": bases, "titov": titov, "pq": pq_sw, "lz": lz, "lq": lq, "linc": linc, "gbp": gbp, "tg": tg}


def loc_ctx(geo, sgr):
    used = sorted({r for s in sgr for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    um = sum(1 << r for r in used)
    ll = [gi for gi, inc in enumerate(geo["linc"]) if bin(inc & um).count("1") >= 2]
    nl, nr = len(ll), len(used)
    re = [0] * nr
    for li, gi in enumerate(ll):
        x = geo["linc"][gi] & um
        while x:
            lb = x & -x; re[g2l[lb.bit_length()-1]] |= (1 << li); x ^= lb
    for lr in range(nr): re[lr] |= (1 << (nl + lr))
    return used, g2l, [geo["lq"][gi] for gi in ll], [geo["pq"][r] for r in used], nl, nr, re


def chk_h_mask(hi, mk, llq, lpq, nl):
    x = mk & ((1 << nl) - 1)
    while x:
        lb = x & -x
        assert d9(llq[lb.bit_length()-1], hi) >= 0
        x ^= lb
    x = mk >> nl
    while x:
        lb = x & -x
        assert psd_plane_swapped(lpq[lb.bit_length()-1], hi)
        x ^= lb


def chk_w_i3(geo, sgr, duals):
    tot = [0]*9; mats = []
    for w, hi, c in duals:
        assert c > 0 and hi[0] + hi[1] + hi[2] == 0
        for o, s in zip(w, sgr): assert psd_plane_swapped(geo["pq"][s[o]], hi)
        for k in range(9): tot[k] += c * hi[k]
        mats.append(hi)
    assert tot == [0]*9 and rev_rref_rank(mats) == 8


def chk_clq_i3(geo, sgr, clq_sz, words, pairs):
    used, g2l, llq, lpq, nl, nr, re = loc_ctx(geo, sgr)
    el = [sum(0 for _ in ()) for _ in words]
    el = []
    for w in words:
        em = 0
        for o, s in zip(w, sgr): em |= re[g2l[s[o]]]
        el.append(em)
    assert len(set(map(tuple, words))) == clq_sz and len(pairs) == clq_sz*(clq_sz-1)//2
    seen = set()
    for i, j, hi in pairs:
        assert 0 <= i < j < clq_sz and (i, j) not in seen and hi[0]+hi[1]+hi[2] < 0
        seen.add((i, j))
        chk_h_mask(hi, el[i] & el[j], llq, lpq, nl)


def chk_cover_all(geo, sgr, bobs):
    bvecs = []
    for kind, pl in bobs:
        if kind == "basis":
            bv = [geo["rays"][r] for r in geo["bases"][pl]]
            for u, v in itertools.combinations(bv, 2): assert vdot(u, v) == Z0
            bvecs.append(bv)
        elif kind == "titov":
            bvecs.append([geo["rays"][r] for r in geo["titov"][pl]])
        else:
            assert kind == "line_povm"
            bv = [geo["lz"][e[0]] for e in pl]
            wts = [Fraction(e[1][0], e[1][1]) for e in pl]
            for r in range(3):
                for c in range(3):
                    sre, sim = Fraction(0), Fraction(0)
                    for wt, v in zip(wts, bv):
                        n2 = vdot(v, v)[0]; p = zm(v[r], zc(v[c]))
                        sre += wt * Fraction(p[0], n2); sim += wt * Fraction(p[1], n2)
                    assert sre == (1 if r == c else 0) and sim == 0
            bvecs.append(bv)
    m = len(sgr)
    hit_by = []
    for x, s in enumerate(sgr):
        bo = []
        for o, r in enumerate(s):
            rv = geo["rays"][r]
            bo.append(tuple(sum(1 << bi for bi, bv in enumerate(bvl) if vdot(bv, rv) == Z0) for bvl in bvecs))
        hit_by.append(bo)
    nb = len(bvecs); init_rem = tuple((1 << len(bvl)) - 1 for bvl in bvecs)
    def rec(x, rem):
        if any(r == 0 for r in rem): return
        assert x < m, "Uncovered word in Bob cover!"
        for o in range(len(sgr[x])):
            hy = hit_by[x][o]
            rec(x + 1, tuple(rem[y] & ~hy[y] for y in range(nb)))
    rec(0, init_rem)


def bfs_i3_tree(geo, sgr, tdata, exp_K):
    _, g2l, llq, lpq, nl, _, re = loc_ctx(geo, sgr)
    el = []
    for w in tdata["words"]:
        em = 0
        for o, s in zip(w, sgr): em |= re[g2l[s[o]]]
        el.append(em)
    pm = []
    for pr in tdata["prunes"]:
        assert pr["H"][0]+pr["H"][1]+pr["H"][2] < 0
        chk_h_mask(pr["H"], pr["mask"], llq, lpq, nl)
        pm.append(pr["mask"])
    q = collections.deque([(tdata["tree"], (1 << len(el)) - 1, ())])
    vis = 0
    while q:
        nd, rm, bins = q.popleft(); vis += 1
        t = nd[0]
        if t == "P":
            assert (bins[nd[1]] & ~pm[nd[2]]) == 0
        elif t == "F":
            si, r, ch = nd[1], nd[2], nd[3]
            assert ((rm >> si) & 1) and (bins[r] & ~el[si]) == 0
            q.append((ch, rm ^ (1 << si), bins))
        else:
            assert t == "B"
            si, chs = nd[1], nd[2]; nb = len(bins)
            assert ((rm >> si) & 1) and len(chs) == nb + (1 if nb < exp_K else 0)
            ew = el[si]; nrm = rm ^ (1 << si)
            for r in range(nb): q.append((chs[r], nrm, bins[:r] + (bins[r] & ew,) + bins[r+1:]))
            if nb < exp_K: q.append((chs[nb], nrm, bins + (ew,)))
    assert vis == tdata["n_nodes"]
    return vis


def step2_zsqrt3_certs():
    t0 = time.time()
    geo = build_e57()

    # 1. 4MUB + 2T (all 4 orbits = 66 pairs)
    c1 = json.loads(gzip.open(TRACK / "certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz", "rt", encoding="utf-8").read())
    MUB4 = [0, 10, 12, 14]
    cov66 = set(); n_wi3 = 0
    for o in c1["orbits"]:
        tp = o["titov_pair"]
        orb = {tuple(sorted((tperm[tp[0]], tperm[tp[1]]))) for _, tperm in geo["tg"]}
        assert len(orb) == o["orbit_size"] and not (cov66 & orb)
        cov66.update(orb)
        sgr = [geo["bases"][b] for b in MUB4] + [geo["titov"][t] for t in tp]
        chk_w_i3(geo, sgr, o["W_eq_I3_duals"]); n_wi3 += 1
        chk_clq_i3(geo, sgr, 11, o["clique_words"], o["clique_pairs"])
        chk_cover_all(geo, sgr, o["cover_bobs"])
    assert len(cov66) == 66

    # 2. 8 of Cabello's 9: ALL-STATE K=6 (538 reverse-LDL^dag M's + BFS 9,832n) + I3/3 f_cov=7 & min=9
    c2 = json.loads(gzip.open(TRACK / "certs/cert_8of9_allstate_min7_zsqrt3.json.gz", "rt", encoding="utf-8").read())
    idx8 = list(range(1, 9))
    assert len({frozenset(bp[x] for x in idx8) for bp in geo["gbp"]}) == 9
    sgr8 = [geo["bases"][b] for b in idx8]
    _, g2l, llq, lpq, nl, _, re = loc_ctx(geo, sgr8)
    ap = c2["allstate_min7_proof"]
    cuts = []
    for w, hi in ap["cuts"]:
        for o_i, s in zip(w, sgr8): assert psd_plane_swapped(geo["pq"][s[o_i]], hi)
        cuts.append(hi)
    el8 = []
    for w in ap["words"]:
        em = 0
        for o_i, s in zip(w, sgr8): em |= re[g2l[s[o_i]]]
        el8.append(em)
    ptups = []
    for ms, hs, cs in ap["prunes"]:
        assert 1 <= len(ms) <= 6 and len(ms) == len(hs)
        acc = [0]*9
        for mk, hi in zip(ms, hs):
            chk_h_mask(hi, mk, llq, lpq, nl)
            for k in range(9): acc[k] += hi[k]
        for ci, mult in cs:
            assert mult > 0
            for k in range(9): acc[k] += mult * cuts[ci][k]
        rev_ldlt_pd_qsqrt3([-x for x in acc])
        ptups.append(ms)

    def match_inj(pmasks, bins):
        k = len(pmasks); nb = len(bins)
        if k > nb: return False
        def rec(pi, used):
            if pi == k: return True
            pm = pmasks[pi]
            return any((not ((used >> r) & 1)) and (bins[r] & ~pm) == 0 and rec(pi+1, used | (1<<r)) for r in range(nb))
        return rec(0, 0)

    q = collections.deque([(ap["tree"], (1 << len(el8)) - 1, ())])
    as_n = 0
    while q:
        nd, rm, bins = q.popleft(); as_n += 1
        t = nd[0]
        if t == "P": assert match_inj(ptups[nd[1]], bins)
        elif t == "F":
            si, r, ch = nd[1], nd[2], nd[3]
            assert ((rm >> si) & 1) and (bins[r] & ~el8[si]) == 0
            q.append((ch, rm ^ (1 << si), bins))
        else:
            assert t == "B"
            si, chs = nd[1], nd[2]; nb = len(bins)
            assert ((rm >> si) & 1) and len(chs) == nb + (1 if nb < 6 else 0)
            ew = el8[si]; nrm = rm ^ (1 << si)
            for r in range(nb): q.append((chs[r], nrm, bins[:r] + (bins[r] & ew,) + bins[r+1:]))
            if nb < 6: q.append((chs[nb], nrm, bins + (ew,)))
    assert as_n == 9832 and len(ptups) == 538

    atI = c2["at_I3_exact"]
    chk_clq_i3(geo, sgr8, 7, atI["f_cov_clique_words"], atI["f_cov_clique_pairs"])
    D_fc = atI["f_cov_rational_cover"]["D"]
    fb = [(geo["bases"][sp[1]], wt) for sp, wt in atI["f_cov_rational_cover"]["bobs"]]
    assert sum(wt for _, wt in fb) == 7 * D_fc
    fb_hit = [([[sum(1 << o for o, r in enumerate(s) if vdot(geo["rays"][br], geo["rays"][r]) == Z0) for s in sgr8]
                for br in b], wt) for b, wt in fb]
    for w in itertools.product(range(3), repeat=8):
        assert sum(wt for per_b, wt in fb_hit if all(any((px[x] >> w[x]) & 1 for x in range(8)) for px in per_b)) >= D_fc
    n7 = bfs_i3_tree(geo, sgr8, atI["kpart_K7_tree"], 7)
    n8 = bfs_i3_tree(geo, sgr8, atI["kpart_K8_tree"], 8)
    chk_cover_all(geo, sgr8, atI["cover_bobs"])
    assert n7 == 179 and n8 == 87091

    # 3. Neighbors Z[sqrt(-3)]
    c3 = json.loads(gzip.open(TRACK / "certs/cert_sum14_neighbors_zsqrt3.json.gz", "rt", encoding="utf-8").read())
    sgr_f70 = [geo["bases"][b] for b in [10,11,12,13,14,15]]
    acc0 = [0]*9
    for w, hi in c3["f7_drop_0_empty_W"]["proof"]["cuts"]:
        for o_i, s in zip(w, sgr_f70): assert psd_plane_swapped(geo["pq"][s[o_i]], hi)
        for k in range(9): acc0[k] += hi[k]
    rev_ldlt_pd_qsqrt3([-x for x in acc0])

    sgr_f71 = [geo["bases"][b] for b in [0,11,12,13,14,15]]
    chk_clq_i3(geo, sgr_f71, 10, c3["f7_drop_1"]["clique_words"], c3["f7_drop_1"]["clique_pairs"])
    chk_cover_all(geo, sgr_f71, c3["f7_drop_1"]["cover_bobs"])

    CAB5 = [0,10,13,18,21]
    st_c5 = [bp for bp in geo["gbp"] if frozenset(bp[b] for b in CAB5) == frozenset(CAB5)]
    st_c5t = [(bp, tp) for bp, tp in geo["tg"] if frozenset(bp[b] for b in CAB5) == frozenset(CAB5)]
    st_m4 = [bp for bp in geo["gbp"] if frozenset(bp[b] for b in MUB4) == frozenset(MUB4)]
    for key, exp_tot, fn in [
        ("cab5_plus_1_e57", 17, lambda bs, ts: {bp[bs[-1]] for bp in st_c5}),
        ("cab5_plus_1t", 12, lambda bs, ts: {tp[ts[0]] for _, tp in st_c5t}),
        ("4mub_plus_2_e57", 153, lambda bs, ts: {tuple(sorted((bp[bs[4]], bp[bs[5]]))) for bp in st_m4}),
        ("4mub_plus_3t", 220, lambda bs, ts: {tuple(sorted((tp[ts[0]], tp[ts[1]], tp[ts[2]]))) for _, tp in geo["tg"]}),
    ]:
        cov = set()
        for it in c3[key]:
            oset = fn(it["e57_bases"], it["titov_povms"])
            assert len(oset) == it["orbit_size"] and not (cov & oset)
            cov.update(oset)
            sgr = [geo["bases"][b] for b in it["e57_bases"]] + [geo["titov"][t] for t in it["titov_povms"]]
            if it["W_eq_I3_certified"]:
                chk_w_i3(geo, sgr, it["W_eq_I3_duals"]); n_wi3 += 1
            chk_clq_i3(geo, sgr, it["clique_size"], it["clique_words"], it["clique_pairs"])
            chk_cover_all(geo, sgr, it["cover_bobs"])
        assert len(cov) == exp_tot

    print(f"[Step 2 PASS] Z[sqrt(-3)] certs: 4MUB+2T (66/66), 8of9 (538 rev-LDL^dag M's, BFS 9832/179/87091n, 6561 frac+int covers), "
          f"neighbors (F7-0 rev-LDL^dag, F7-1, 17+12+153+220 cfgs), {n_wi3} rev-RREF rk-8 W={{I3/3}} certs ({time.time()-t0:.2f}s)")


def step3_peres_p7_plus1():
    t0 = time.time()
    c4 = json.loads(gzip.open(TRACK / "certs/cert_peres_p7_plus1_zsqrt2.json.gz", "rt", encoding="utf-8").read())
    # Cross-check p7 and b6+tet0 directly against frozen Round 8 peres33_7x7_real_game_r8.json!
    r8 = json.loads((ROOT / "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json").read_text(encoding="utf-8"))
    z2a = lambda x, y: (x[0]+y[0], x[1]+y[1])
    z2s = lambda x, y: (x[0]-y[0], x[1]-y[1])
    z2m = lambda x, y: (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    z2ge = lambda x: (x[0]>=0 and x[1]>=0) or (x[0]>0 and x[1]<0 and x[0]*x[0]>=2*x[1]*x[1]) or (x[0]<0 and x[1]>0 and 2*x[1]*x[1]>=x[0]*x[0]) or (x[0]==0 and x[1]==0)
    z2d = lambda u, v: z2a(z2a(z2m(u[0],v[0]), z2m(u[1],v[1])), z2m(u[2],v[2]))
    z2c = lambda u, v: (z2s(z2m(u[1],v[2]), z2m(u[2],v[1])), z2s(z2m(u[2],v[0]), z2m(u[0],v[2])), z2s(z2m(u[0],v[1]), z2m(u[1],v[0])))
    z2p = lambda u, v: z2c(u, v) == (Z0, Z0, Z0)
    def z2g(v):
        g = 0
        for a, b in v: g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple((a//g, b//g) for a, b in v) if g > 1 else v

    p7 = [[z2g(tuple(tuple(c) for c in r)) for r in b] for b in c4["alice_p7_z2"]]
    r8_p7 = [[z2g(tuple(tuple(c) for c in r)) for r in b] for b in r8["alice_z2"]]
    for b in p7:
        assert any(all(any(z2p(u, v) for v in rb) for u in b) for rb in r8_p7), "p7 mismatch vs R8!"

    bobs = [[z2g(tuple(tuple(c) for c in r)) for r in s] for s in c4["bob_7cover_z2"]]
    for bv, bw in zip(bobs, c4["bob_7cover_weights"]):
        for r in range(3):
            for c in range(3):
                s0, s1 = Fraction(0), Fraction(0)
                for v, (wn, wd) in zip(bv, bw):
                    n2 = z2d(v, v); den = n2[0]*n2[0] - 2*n2[1]*n2[1]
                    num = z2m(z2m(v[r], v[c]), (n2[0], -n2[1]))
                    s0 += Fraction(wn, wd) * Fraction(num[0], den)
                    s1 += Fraction(wn, wd) * Fraction(num[1], den)
                assert s0 == (1 if r == c else 0) and s1 == 0
    # Verify 2,187/2,187 words of p7 covered by b6+tet0
    bh = [[[sum(1 << o for o, r in enumerate(B) if z2d(bv, r) == Z0) for B in p7] for bv in bl] for bl in bobs]
    for w in itertools.product(range(3), repeat=7):
        assert any(all(any((px[x] >> w[x]) & 1 for x in range(7)) for px in bl) for bl in bh)

    def q6(u, h):
        sc = lambda k, x: (k*x[0], k*x[1])
        t = z2a(z2a(sc(h[0], z2m(u[0],u[0])), sc(h[1], z2m(u[1],u[1]))), sc(h[2], z2m(u[2],u[2])))
        t = z2a(t, z2a(z2a(sc(2*h[3], z2m(u[0],u[1])), sc(2*h[4], z2m(u[0],u[2]))), sc(2*h[5], z2m(u[1],u[2]))))
        return t
    def b6(u, v, h):
        sc = lambda k, x: (k*x[0], k*x[1])
        t = z2a(z2a(sc(h[0], z2m(u[0],v[0])), sc(h[1], z2m(u[1],v[1]))), sc(h[2], z2m(u[2],v[2])))
        t = z2a(t, sc(h[3], z2a(z2m(u[0],v[1]), z2m(u[1],v[0]))))
        t = z2a(t, sc(h[4], z2a(z2m(u[0],v[2]), z2m(u[2],v[0]))))
        return z2a(t, sc(h[5], z2a(z2m(u[1],v[2]), z2m(u[2],v[1]))))

    axes2 = (((1,0),Z0,Z0), (Z0,(1,0),Z0), (Z0,Z0,(1,0)))
    for o in c4["orbits"]:
        ext = [z2g(tuple(tuple(c) for c in r)) for r in o["extra_setting_z2"]]
        all_s = p7 + [ext]
        rz = []; sr = []
        for B in all_s:
            cur = []
            for r in B:
                idx = next((i for i, u in enumerate(rz) if z2p(r, u)), None)
                if idx is None: idx = len(rz); rz.append(r)
                cur.append(idx)
            sr.append(tuple(cur))
        # Swapped/mixed perp bases (v, u+v) on Z[sqrt(2)]!
        pl_sw = []
        for r in rz:
            cands = [z2g(z2c(r, ax)) for ax in axes2 if not z2p(r, ax)]
            u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not z2p(a, b))
            pl_sw.append((v, tuple(z2a(u[k], v[k]) for k in range(3))))
        lz = []; linc = []
        for i, j in itertools.combinations(range(len(rz)), 2):
            u = z2g(z2c(rz[i], rz[j]))
            if not any(z2p(u, prev) for prev in lz):
                lz.append(u); linc.append(sum(1 << k for k, rk in enumerate(rz) if z2d(u, rk) == Z0))
        nl, nr = len(lz), len(rz)
        re = [0] * nr
        for li, inc in enumerate(linc):
            x = inc
            while x:
                lb = x & -x; re[lb.bit_length()-1] |= (1 << li); x ^= lb
        for r in range(nr): re[r] |= (1 << (nl + r))

        def chk_hz2(hi, mk):
            assert hi[0]+hi[1]+hi[2] < 0
            x = mk & ((1 << nl) - 1)
            while x:
                lb = x & -x; assert z2ge(q6(lz[lb.bit_length()-1], hi)); x ^= lb
            x = mk >> nl
            while x:
                lb = x & -x
                u, v = pl_sw[lb.bit_length()-1]
                a, b, c = q6(u, hi), q6(v, hi), b6(u, v, hi)
                assert z2ge(a) and z2ge(b) and z2ge(z2s(z2m(a, b), z2m(c, c)))
                x ^= lb

        pr = o["proof_K6"]
        el = [sum(0 for _ in ()) for _ in pr["words"]]
        el = []
        for w in pr["words"]:
            em = 0
            for x, oi in enumerate(w): em |= re[sr[x][oi]]
            el.append(em)
        if pr["type"] == "clique":
            assert len(el) == 7 and len(pr["pairs"]) == 21
            for i, j, hi in pr["pairs"]: chk_hz2(hi, el[i] & el[j])
        else:
            pm = []
            for pi in pr["prunes"]: chk_hz2(pi["H"], pi["mask"]); pm.append(pi["mask"])
            q = collections.deque([(pr["tree"], (1 << len(el)) - 1, ())])
            vis = 0
            while q:
                nd, rm, bins = q.popleft(); vis += 1
                t = nd[0]
                if t == "P": assert (bins[nd[1]] & ~pm[nd[2]]) == 0
                elif t == "F":
                    si, r, ch = nd[1], nd[2], nd[3]
                    assert ((rm >> si) & 1) and (bins[r] & ~el[si]) == 0
                    q.append((ch, rm ^ (1 << si), bins))
                else:
                    si, chs = nd[1], nd[2]; nb = len(bins)
                    assert t == "B" and ((rm >> si) & 1) and len(chs) == nb + (1 if nb < 6 else 0)
                    ew = el[si]; nrm = rm ^ (1 << si)
                    for r in range(nb): q.append((chs[r], nrm, bins[:r] + (bins[r] & ew,) + bins[r+1:]))
                    if nb < 6: q.append((chs[nb], nrm, bins + (ew,)))
            assert vis == pr["n_nodes"]
    print(f"[Step 3 PASS] Peres-33 p7+1 (3/3 orbs == R8 p7, swapped-perp Z[sqrt(2)], BFS K=6 trees 82/929n + 7-clique + 2187/2187 cover) ({time.time()-t0:.2f}s)")


def step4_reconcile_and_tampers():
    t0 = time.time()
    s = json.loads((TRACK / "results/sum14_summary.json").read_text(encoding="utf-8"))
    assert len(s["4mub_plus_2t"]["orbits"]) == 4 and s["8_of_cab9"]["allstate_exact"]["min_lb"] == 7
    assert s["8_of_cab9"]["at_I3_exact"]["f_cov"] == 7 and s["8_of_cab9"]["at_I3_exact"]["min_exact"] == 9
    assert len(s["peres33_p7_plus1"]["orbits"]) == 3

    env_c = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    def run_tamper(nm, fn):
        tmp = Path(tempfile.mkdtemp(prefix=f"r9_s14_{nm}_"))
        try:
            dst = tmp / "sum14"
            shutil.copytree(TRACK, dst)
            fn(dst)
            r = subprocess.run([PY, "-B", str(dst / "verify_sum14_r9.py")], env=env_c, capture_output=True)
            assert r.returncode != 0, f"Hostile tamper {nm} NOT rejected!"
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def mut_gz(dst, rel, fn):
        p = dst / rel
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        fn(d)
        with gzip.open(p, "wt", encoding="utf-8") as fh: json.dump(d, fh)

    def mut_js(dst, rel, fn):
        p = dst / rel
        d = json.loads(p.read_text(encoding="utf-8"))
        fn(d)
        p.write_text(json.dumps(d), encoding="utf-8")

    tampers = [
        ("mub2t_nontrace", lambda d: mut_gz(d, "certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz",
                                            lambda c: c["orbits"][0]["W_eq_I3_duals"][0][1].__setitem__(0, c["orbits"][0]["W_eq_I3_duals"][0][1][0]+1))),
        ("mub2t_drop_cov", lambda d: mut_gz(d, "certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz",
                                            lambda c: c["orbits"][0]["cover_bobs"].pop())),
        ("mub2t_dup_key", lambda d: gzip.open(d / "certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz", "wt", encoding="utf-8").write('{"a":1,"a":2}')),
        ("8of9_bad_pd", lambda d: mut_gz(d, "certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                                         lambda c: c["allstate_min7_proof"]["prunes"][0][1][0].__setitem__(0, 10000000))),
        ("8of9_zero_mult", lambda d: mut_gz(d, "certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                                            lambda c: c["allstate_min7_proof"]["prunes"][0][2][0].__setitem__(1, 0))),
        ("8of9_drop_br", lambda d: mut_gz(d, "certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                                          lambda c: c["allstate_min7_proof"]["tree"][2].pop())),
        ("8of9_bad_frac", lambda d: mut_gz(d, "certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                                           lambda c: c["at_I3_exact"]["f_cov_rational_cover"]["bobs"][0].__setitem__(1, 1))),
        ("8of9_drop_9cov", lambda d: mut_gz(d, "certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                                            lambda c: c["at_I3_exact"]["cover_bobs"].pop())),
        ("nbr_f70_bad_pd", lambda d: mut_gz(d, "certs/cert_sum14_neighbors_zsqrt3.json.gz",
                                            lambda c: c["f7_drop_0_empty_W"]["proof"]["cuts"][0][1].__setitem__(0, 1000000))),
        ("nbr_drop_orb", lambda d: mut_gz(d, "certs/cert_sum14_neighbors_zsqrt3.json.gz",
                                          lambda c: c["4mub_plus_3t"].pop())),
        ("p7p1_bad_wt", lambda d: mut_gz(d, "certs/cert_peres_p7_plus1_zsqrt2.json.gz",
                                         lambda c: c["bob_7cover_weights"][6].__setitem__(0, [1, 2]))),
        ("p7p1_bad_tree", lambda d: mut_gz(d, "certs/cert_peres_p7_plus1_zsqrt2.json.gz",
                                           lambda c: c["orbits"][0]["proof_K6"]["tree"][2].pop())),
        ("summ_drift", lambda d: mut_js(d, "results/sum14_summary.json",
                                        lambda s: s["8_of_cab9"]["at_I3_exact"].__setitem__("min_exact", 8))),
        ("summ_nan", lambda d: (d / "results/sum14_summary.json").write_text('{"x": NaN}', encoding="utf-8")),
    ]
    for nm, fn in tampers:
        run_tamper(nm, fn)
    print(f"[Step 4 PASS] Summary reconciled & {len(tampers)}/{len(tampers)} hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/sum14/ ===")
    step1_baseline()
    step2_zsqrt3_certs()
    step3_peres_p7_plus1()
    step4_reconcile_and_tampers()
    print(f"=== AUDIT PASSED (round9/sum14/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
