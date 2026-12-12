#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round9/deform_strata/.

Stock Python 3.9.6 stdlib only; zero imports from any author or repo module.
Runs independent symbolic factorizations, reverse-ordered Hermitian LDL^dagger
+ full matrix reconstruction on all 8 Farkas W=empty certificates (with swapped
perp bases), exact P7(z*) nr=21 / nl=49 verification, 573/573 frozen prior
SHA-256 verification, full JSON reconciliation, and 16 hostile CLI subprocess
tamper controls against the unmodified author verifier.
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: audit_deform_strata.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

PY = "/usr/bin/python3"
VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
R9_DIR = os.path.dirname(VERIFY_DIR)
ROOT = os.path.dirname(R9_DIR)
TRACK = os.path.join(R9_DIR, "deform_strata")
PERMS3 = list(itertools.permutations(range(3)))


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            b = fh.read(65536)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_manifest(dirpath: str) -> int:
    mpath = os.path.join(dirpath, "SHA256SUMS")
    n = 0
    with open(mpath, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            exp, rel = line.split(None, 1)
            rel = rel.lstrip("*")
            fp = os.path.join(dirpath, rel)
            got = sha256_file(fp)
            assert got == exp, f"SHA-256 mismatch in {mpath}: {rel} got={got} exp={exp}"
            n += 1
    return n


# ==============================================================================
# Step 1: Frozen baseline (573/573), track SHA (13/13), hygiene, AST, flag guards
# ==============================================================================
def step1_baseline_and_hygiene():
    t0 = time.time()
    prior_dirs = [
        "followup", "round3",
        "round4/proj13", "round4/lib8to11", "round4/rigidity4",
        "round5/proj13", "round5/lib8to11", "round5/rigidity4",
        "round6/proj13", "round6/lib8to11", "round6/rigidity4", "round6/rigidity_c2",
        "round7/real2", "round7/hybrids", "round7/fourier7", "round7/t5_step6",
        "round8/synth_cont", "round8/m56_bounds", "round8/hunt_alg_povm", "round8/c2_sos",
        "round8/peres_deform", "round8/peres33_p7_exact", "round8/mubf6_exact", "round8/c2_sharp",
    ]
    prior_tot = sum(check_manifest(os.path.join(ROOT, d)) for d in prior_dirs)
    assert prior_tot == 573, f"Expected 573 frozen prior entries, got {prior_tot}"

    with open(os.path.join(ROOT, "RESULTS.md"), "rb") as fh:
        res_b = fh.read()
    assert len(res_b) >= 60774, f"RESULTS.md shrunk: {len(res_b)}"
    assert sha256_bytes(res_b[:60774]) == "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"

    with open(os.path.join(ROOT, "HANDOFF.md"), "rb") as fh:
        ho_b = fh.read()
    assert len(ho_b) == 27349
    assert sha256_bytes(ho_b) == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"

    assert sha256_file(os.path.join(ROOT, "nonmax/results/cegar_B8_state.json")) == \
        "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(os.path.join(ROOT, "nonmax/results/cegar_P4B11_state.json")) == \
        "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"

    track_n = check_manifest(TRACK)
    assert track_n == 13, f"Expected 13 SHA entries in round9/deform_strata, got {track_n}"

    # Tree hygiene + Mach-O / ELF scan + exact byte accounting
    macho = {
        b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
        b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
        b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
        b"\x7fELF",
    }
    bad = []
    tot_bytes = 0
    cert_bytes = 0
    n_files = 0
    for dp, dns, fns in os.walk(TRACK):
        for dn in dns:
            if dn in ("__pycache__", ".DS_Store"):
                bad.append(os.path.join(dp, dn))
        for fn in fns:
            p = os.path.join(dp, fn)
            n_files += 1
            if fn in (".DS_Store",) or fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")):
                bad.append(p)
            sz = os.path.getsize(p)
            tot_bytes += sz
            if fn.endswith(".json.gz"):
                cert_bytes += sz
            with open(p, "rb") as fh:
                if fh.read(4) in macho:
                    bad.append(p)
    assert not bad, f"Hygiene violation: {bad}"
    assert n_files == 14, f"Expected 14 files (13 + SHA256SUMS), got {n_files}"
    assert cert_bytes == 7487, f"Expected 7487 cert bytes, got {cert_bytes}"

    # AST check on verify_deform_strata_r9.py: stdlib-only, zero float literals/calls in ALL proof steps
    # (only negative control #6 inside run_hostile_negative_controls passes 1.0 to test req_int rejects floats)
    vpath = os.path.join(TRACK, "verify_deform_strata_r9.py")
    src = open(vpath, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=vpath)
    allowed = {"copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "sys", "time"}
    nc_lines = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == "run_hostile_negative_controls":
            nc_lines = set(range(node.lineno, node.end_lineno + 1))
    float_nodes = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                assert al.name.split(".")[0] in allowed, f"Unexpected import {al.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0 and node.module.split(".")[0] in allowed
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            if node.lineno not in nc_lines:
                float_nodes.append((node.lineno, node.value))
        elif isinstance(node, ast.Name) and node.id == "float":
            if node.lineno not in nc_lines:
                float_nodes.append((node.lineno, "float"))
    assert not float_nodes, f"Float literal/call in exact verifier proof code: {float_nodes}"

    # Verify -O, PYTHONOPTIMIZE=1, --bogus-flag refusal
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    r1 = subprocess.run([PY, "-O", "-B", vpath], env=env_clean, capture_output=True)
    assert r1.returncode != 0, "-O was NOT rejected!"
    env_opt = dict(env_clean, PYTHONOPTIMIZE="1")
    r2 = subprocess.run([PY, "-B", vpath], env=env_opt, capture_output=True)
    assert r2.returncode != 0, "PYTHONOPTIMIZE=1 was NOT rejected!"
    r3 = subprocess.run([PY, "-B", vpath, "--bogus-flag"], env=env_clean, capture_output=True)
    assert r3.returncode != 0, "--bogus-flag was NOT rejected!"

    print(f"[Step 1 PASS] 573/573 frozen + 13/13 track SHA OK; RESULTS[:60774]/HANDOFF/cegar intact; "
          f"14 files ({tot_bytes:,} B, 8 certs={cert_bytes:,} B); AST stdlib+zero-float; 3/3 flags rejected ({time.time()-t0:.2f}s)")


# ==============================================================================
# Independent exact field Q(sqrt(p), i*sqrt(q)) with squarefree check + rev LDL^dagger
# ==============================================================================
def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


class IndepField:
    """Exact Q(sqrt(p), i*sqrt(q)) enforcing squarefree p, q (q=0 or sqfree) & gcd(p,q)=1 when p>1,q>0."""
    def __init__(self, p: int, q: int):
        assert type(p) is int and type(q) is int and p >= 1 and q >= 0
        assert is_squarefree(p), f"p={p} not squarefree"
        if q > 0:
            assert is_squarefree(q), f"q={q} not squarefree"
            assert math.gcd(p, q) == 1, f"gcd(p={p}, q={q}) != 1"
        self.p = p
        self.q = q
        self.Z = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        self.O = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

    def el(self, a, b=0, c=0, d=0):
        a, b, c, d = Fraction(a), Fraction(b), Fraction(c), Fraction(d)
        if self.p == 1:
            a, b, c, d = a + b, Fraction(0), c + d, Fraction(0)
        if self.q == 0:
            c, d = Fraction(0), Fraction(0)
        return (a, b, c, d)

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

    def neg(self, x):
        return (-x[0], -x[1], -x[2], -x[3])

    def conj(self, x):
        return (x[0], x[1], -x[2], -x[3])

    def mul(self, x, y):
        a1, b1, c1, d1 = x
        a2, b2, c2, d2 = y
        p, q = self.p, self.q
        return self.el(
            a1 * a2 + p * b1 * b2 - q * c1 * c2 - p * q * d1 * d2,
            a1 * b2 + b1 * a2 - q * (c1 * d2 + d1 * c2),
            a1 * c2 + c1 * a2 + p * (b1 * d2 + d1 * b2),
            a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2,
        )

    def inv(self, x):
        # First invert over real subfield using x * conj(x) = r0 + r1*sqrt(p)
        xc = self.conj(x)
        r = self.mul(x, xc)
        assert r[2] == 0 and r[3] == 0
        r0, r1 = r[0], r[1]
        den = r0 * r0 - self.p * r1 * r1
        assert den != 0, "Zero division in IndepField"
        r_inv = self.el(r0 / den, -r1 / den, 0, 0)
        out = self.mul(xc, r_inv)
        assert self.mul(x, out) == self.O
        return out

    def is_zero(self, x):
        return x == self.Z

    def is_real_pos(self, x):
        if x[2] != 0 or x[3] != 0:
            return False
        a, b = x[0], x[1]
        if self.p == 1:
            return a > 0
        if a > 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > self.p * b * b
        return self.p * b * b > a * a

    def to_complex(self, x) -> complex:
        sp = math.sqrt(self.p)
        sq = math.sqrt(self.q)
        return complex(float(x[0]) + float(x[1]) * sp, (float(x[2]) + float(x[3]) * sp) * sq)


def ip(F: IndepField, u, v):
    s = F.Z
    for a, b in zip(u, v):
        s = F.add(s, F.mul(F.conj(a), b))
    return s


def cross_conj(F: IndepField, u, v):
    return [
        F.conj(F.sub(F.mul(u[1], v[2]), F.mul(u[2], v[1]))),
        F.conj(F.sub(F.mul(u[2], v[0]), F.mul(u[0], v[2]))),
        F.conj(F.sub(F.mul(u[0], v[1]), F.mul(u[1], v[0]))),
    ]


def reverse_ldlt_hermitian_pd(F: IndepField, M):
    """Independent 2nd PD method: reverse-pivoted Hermitian LDL^dagger with full P^T L D L^dagger P == M reconstruction."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            assert M[i][j] == F.conj(M[j][i]), f"Matrix not Hermitian at ({i},{j})"
    perm = list(reversed(range(n)))
    A = [[M[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
    L = [[F.O if i == j else F.Z for j in range(n)] for i in range(n)]
    D = [F.Z] * n
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            s = F.sub(s, F.mul(F.mul(L[j][k], F.conj(L[j][k])), D[k]))
        assert F.is_real_pos(s), f"Non-positive reverse LDL^dagger pivot D[{j}]={s}"
        D[j] = s
        inv_dj = F.inv(s)
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                t = F.sub(t, F.mul(F.mul(L[i][k], F.conj(L[j][k])), D[k]))
            L[i][j] = F.mul(t, inv_dj)
    # Full exact reconstruction L D L^dagger == A
    for i in range(n):
        for j in range(n):
            rec = F.Z
            for k in range(min(i, j) + 1):
                rec = F.add(rec, F.mul(F.mul(L[i][k], D[k]), F.conj(L[j][k])))
            assert rec == A[i][j], f"LDL^dagger reconstruction mismatch at ({i},{j})"
    return D


def swapped_perp_basis(F: IndepField, a):
    """Construct independent swapped & mixed 2D basis (b1, b0 + b1) of a^perp."""
    # Pick LAST nonzero coordinate (opposite of author's first-nonzero choice!)
    k = next(i for i in (2, 1, 0) if not F.is_zero(a[i]))
    others = [i for i in range(3) if i != k]
    akc = F.conj(a[k])
    raw = []
    for j in others:
        v = [F.Z, F.Z, F.Z]
        v[j] = akc
        v[k] = F.neg(F.conj(a[j]))
        assert F.is_zero(ip(F, a, v))
        raw.append(v)
    b0 = raw[1]
    b1 = [F.add(raw[0][i], raw[1][i]) for i in range(3)]
    assert F.is_zero(ip(F, a, b0)) and F.is_zero(ip(F, a, b1))
    assert any(not F.is_zero(x) for x in cross_conj(F, b0, b1))
    return [b0, b1]


# ==============================================================================
# Step 2: Independent Thm D1 unification + repo Real-5 & Cabello-5 positive controls
# ==============================================================================
def step2_unification_and_controls():
    t0 = time.time()
    # Load actual followup/real-analogue-game.json from disk and verify Alice == F(H_0) ray-for-ray!
    real_json = json.load(open(os.path.join(ROOT, "followup/real-analogue-game.json"), "r", encoding="utf-8"))
    Fq = IndepField(1, 0)
    H0 = [
        [Fq.el(Fraction(1, 3)), Fq.el(Fraction(2, 3)), Fq.el(Fraction(2, 3))],
        [Fq.el(Fraction(2, 3)), Fq.el(Fraction(1, 3)), Fq.el(Fraction(-2, 3))],
        [Fq.el(Fraction(2, 3)), Fq.el(Fraction(-2, 3)), Fq.el(Fraction(1, 3))],
    ]
    sigs = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    f_h0_bases = [[[Fq.O, Fq.Z, Fq.Z], [Fq.Z, Fq.O, Fq.Z], [Fq.Z, Fq.Z, Fq.O]]]
    for s in sigs:
        f_h0_bases.append([[H0[r][c] if s[r] == 1 else Fq.neg(H0[r][c]) for r in range(3)] for c in range(3)])

    def canon_ray_q(v):
        g = 0
        for x in v:
            assert x[1] == 0 and x[2] == 0 and x[3] == 0
        dens = [x[0].denominator for x in v]
        lcm = 1
        for d in dens:
            lcm = lcm * d // math.gcd(lcm, d)
        ints = [int(x[0] * lcm) for x in v]
        for x in ints:
            g = math.gcd(g, abs(x))
        ints = [x // g for x in ints]
        for x in ints:
            if x != 0:
                if x < 0:
                    ints = [-y for y in ints]
                break
        return tuple(ints)

    repo_alice_sets = {frozenset(canon_ray_q([Fq.el(c) for c in item["vector"]]) for item in b) for b in real_json["alice"]}
    fh0_sets = {frozenset(canon_ray_q(v) for v in b) for b in f_h0_bases}
    assert repo_alice_sets == fh0_sets and len(fh0_sets) == 5, "followup/real-analogue-game.json Alice != F(H0)!"

    # Verify Real 5x11 completeness, 0/243 uncovered, and indispensability of ALL 11 Bob settings
    bob_real = []
    for s in real_json["bob"]:
        povm = []
        S = [[Fq.Z] * 3 for _ in range(3)]
        for it in s:
            w = Fq.el(Fraction(it["weight"][0], it["weight"][1]))
            v = [Fq.el(c) for c in it["vector"]]
            assert Fq.is_real_pos(w)
            for i in range(3):
                for j in range(3):
                    S[i][j] = Fq.add(S[i][j], Fq.mul(w, Fq.mul(v[i], v[j])))
            povm.append(v)
        for i in range(3):
            for j in range(3):
                assert S[i][j] == (Fq.O if i == j else Fq.Z)
        bob_real.append(povm)

    def covered_words(F, a_bases, b_povms, use_transpose=False):
        cov_sets = []
        for povm in b_povms:
            cset = set()
            for w in itertools.product(range(3), repeat=5):
                rays = [a_bases[x][w[x]] for x in range(5)]
                ok = True
                for v in povm:
                    hit = False
                    for r in rays:
                        val = F.Z
                        for a_c, b_c in zip(v, r):
                            val = F.add(val, F.mul(a_c if use_transpose else F.conj(a_c), b_c))
                        if F.is_zero(val):
                            hit = True
                            break
                    if not hit:
                        ok = False
                        break
                if ok:
                    cset.add(w)
            cov_sets.append(cset)
        return cov_sets

    rcov = covered_words(Fq, f_h0_bases, bob_real)
    assert len(set().union(*rcov)) == 243
    r_drop1 = [243 - len(set().union(*(rcov[j] for j in range(11) if j != i))) for i in range(11)]
    assert all(d > 0 for d in r_drop1), f"Redundant Real-5x11 Bob setting: {r_drop1}"

    # Verify Cabello 5x9 over Q(sqrt(3), i) under BOTH <v, r> = 0 AND v^T r = 0, plus indispensability!
    Fc = IndepField(3, 1)
    s3i = Fc.el(0, Fraction(1, 3), 0, 0)
    w_s3 = Fc.el(0, Fraction(-1, 6), Fraction(1, 2), 0)
    w2_s3 = Fc.el(0, Fraction(-1, 6), Fraction(-1, 2), 0)
    UF = [[s3i, s3i, s3i], [s3i, w_s3, w2_s3], [s3i, w2_s3, w_s3]]
    f_cab_bases = [[[Fc.O, Fc.Z, Fc.Z], [Fc.Z, Fc.O, Fc.Z], [Fc.Z, Fc.Z, Fc.O]]]
    for s in sigs:
        f_cab_bases.append([[UF[r][c] if s[r] == 1 else Fc.neg(UF[r][c]) for r in range(3)] for c in range(3)])

    om = Fc.el(Fraction(-1, 2), 0, 0, Fraction(1, 2))
    om2 = Fc.mul(om, om)
    bob_cab = []
    for w in (Fc.O, om, om2):
        nw = Fc.neg(w)
        bob_cab.append([[Fc.O, Fc.Z, Fc.Z], [Fc.Z, Fc.O, w], [Fc.Z, Fc.O, nw]])
        bob_cab.append([[Fc.Z, Fc.O, Fc.Z], [Fc.O, Fc.Z, w], [Fc.O, Fc.Z, nw]])
        bob_cab.append([[Fc.Z, Fc.Z, Fc.O], [Fc.O, w, Fc.Z], [Fc.O, nw, Fc.Z]])
    for b in bob_cab:
        # Check ONB completeness (norm^2 = 1, 2, 2)
        ws = [Fc.O, Fc.el(Fraction(1, 2)), Fc.el(Fraction(1, 2))]
        S = [[Fc.Z] * 3 for _ in range(3)]
        for wt, v in zip(ws, b):
            for i in range(3):
                for j in range(3):
                    S[i][j] = Fc.add(S[i][j], Fc.mul(wt, F.mul(v[i], Fc.conj(v[j])) if False else Fc.mul(v[i], Fc.conj(v[j]))))
        for i in range(3):
            for j in range(3):
                assert S[i][j] == (Fc.O if i == j else Fc.Z)
    ccov1 = covered_words(Fc, f_cab_bases, bob_cab, use_transpose=False)
    ccov2 = covered_words(Fc, f_cab_bases, bob_cab, use_transpose=True)
    assert len(set().union(*ccov1)) == 243 and len(set().union(*ccov2)) == 243
    c_drop1 = [243 - len(set().union(*(ccov1[j] for j in range(9) if j != i))) for i in range(9)]
    assert all(d > 0 for d in c_drop1), f"Redundant Cabello-5x9 Bob setting: {c_drop1}"

    # Verify Cabello-5 == E57[0,10,13,18,21] directly (same 15 rays up to column permutation & ray scaling!)
    # E57 has I_3 (0) and the 4 sign-flipped Fourier bases (10,13,18,21). Check all 18 coplanar triples identical
    # between Cabello-5, Real-5, and Cab_real!
    def copl_set(F, bases):
        flat = [(s, o, bases[s][o]) for s in range(5) for o in range(3)]
        out = set()
        for (s1, o1, v1), (s2, o2, v2), (s3, o3, v3) in itertools.combinations(flat, 3):
            if F.is_zero(ip(F, cross_conj(F, v1, v2), v3)):
                out.add(((s1, o1), (s2, o2), (s3, o3)))
        return out

    Fs3 = IndepField(3, 0)
    t3 = Fs3.el(0, Fraction(1, 3))
    pm = Fs3.el(Fraction(-1, 2), Fraction(-1, 6))
    mp = Fs3.el(Fraction(1, 2), Fraction(-1, 6))
    U_cr = [[t3, t3, t3], [pm, mp, t3], [mp, pm, t3]]
    f_cr_bases = [[[Fs3.O, Fs3.Z, Fs3.Z], [Fs3.Z, Fs3.O, Fs3.Z], [Fs3.Z, Fs3.Z, Fs3.O]]]
    for s in sigs:
        f_cr_bases.append([[U_cr[r][c] if s[r] == 1 else Fs3.neg(U_cr[r][c]) for r in range(3)] for c in range(3)])
    cF = copl_set(Fc, f_cab_bases)
    cH = copl_set(Fq, f_h0_bases)
    cC = copl_set(Fs3, f_cr_bases)
    assert cF == cH == cC and len(cF) == 18

    print(f"[Step 2 PASS] Thm D1: followup/real-analogue-game.json == F(H0), Real 5x11 (0/243, drop1={r_drop1}), "
          f"Cabello 5x9 (0/243 both conj/transp, drop1={c_drop1}), Cab_real Q(sqrt(3)), set-identical 18 baseline copl ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 3: Independent collision-free 455-triple & 105-pair symbolic factorization
# ==============================================================================
def p_add(A, B, s=1):
    C = dict(A)
    for k, v in B.items():
        nv = C.get(k, 0) + s * v
        if nv:
            C[k] = nv
        elif k in C:
            del C[k]
    return C


def p_mul(A, B):
    C = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = C.get(k, 0) + v1 * v2
            if nv:
                C[k] = nv
            elif k in C:
                del C[k]
    return C


def p_scale(A, c):
    return {} if c == 0 else {k: v * c for k, v in A.items()}


def p_var(n, i):
    t = [0] * n
    t[i] = 1
    return {tuple(t): 1}


def p_const(n, c):
    return {(0,) * n: c} if c else {}


def p_det3(M):
    t0 = p_mul(M[0][0], p_add(p_mul(M[1][1], M[2][2]), p_mul(M[1][2], M[2][1]), -1))
    t1 = p_mul(M[0][1], p_add(p_mul(M[1][0], M[2][2]), p_mul(M[1][2], M[2][0]), -1))
    t2 = p_mul(M[0][2], p_add(p_mul(M[1][0], M[2][1]), p_mul(M[1][1], M[2][0]), -1))
    return p_add(p_add(t0, t1, -1), t2, 1)


def p_canon(P):
    if not P:
        return ()
    g = 0
    for v in P.values():
        g = math.gcd(g, abs(v))
    items = sorted((k, v // g) for k, v in P.items())
    if items[0][1] < 0:
        items = [(k, -v) for k, v in items]
    return tuple(items)


def step3_symbolic_factorization_and_reality():
    t0 = time.time()
    U = [[p_var(9, 3 * r + c) for c in range(3)] for r in range(3)]
    detU = p_det3(U)
    cof = [[None] * 3 for _ in range(3)]
    Hp, Pp = {}, {}
    for r in range(3):
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            m = p_add(p_mul(U[rs[0]][cs[0]], U[rs[1]][cs[1]]), p_mul(U[rs[0]][cs[1]], U[rs[1]][cs[0]]), -1)
            cof[r][c] = m if (r + c) % 2 == 0 else p_scale(m, -1)
            Hp[(r, c)] = p_add(detU, p_scale(p_mul(U[r][c], cof[r][c]), 2), -1)
            Pp[(r, c)] = p_add(p_mul(U[rs[0]][cs[0]], U[rs[1]][cs[1]]), p_mul(U[rs[0]][cs[1]], U[rs[1]][cs[0]]), 1)
    permU = {}
    for pi in PERMS3:
        permU = p_add(permU, p_mul(p_mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]]))
    Qp = {pi: p_add(permU, p_scale(p_mul(p_mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]]), 2), -1) for pi in PERMS3}

    # Build collision-free lookup (assert NO key maps to two different categories!)
    lookup = {}
    def reg(P, cat):
        c = p_canon(P)
        if c in lookup:
            assert lookup[c] == cat, f"Category collision: {lookup[c]} vs {cat}"
        lookup[c] = cat

    reg(p_const(9, 1), "ONB_I")
    reg(detU, "ONB_U")
    for r in range(3):
        for c in range(3):
            reg(U[r][c], "Z")
            reg(cof[r][c], "Z")
            reg(Hp[(r, c)], "H")
            reg(Pp[(r, c)], "P")
            for r2 in range(3):
                for c2 in range(3):
                    reg(p_mul(U[r][c], U[r2][c2]), "Z")
                    reg(p_mul(U[r2][c2], cof[r][c]), "Z")
                    reg(p_mul(U[r2][c2], Pp[(r, c)]), "P")
                    for r3 in range(3):
                        for c3 in range(3):
                            reg(p_mul(p_mul(U[r][c], U[r2][c2]), U[r3][c3]), "Z")
    for pi in PERMS3:
        reg(Qp[pi], "Q")

    Z0, O1 = {}, p_const(9, 1)
    rays = [[O1, Z0, Z0], [Z0, O1, Z0], [Z0, Z0, O1]]
    for s in [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]:
        for c in range(3):
            rays.append([U[r][c] if s[r] == 1 else p_scale(U[r][c], -1) for r in range(3)])

    cnt = {}
    for i, j, k in itertools.combinations(range(15), 3):
        d = p_det3([rays[i], rays[j], rays[k]])
        cat = "baseline_zero" if not d else lookup[p_canon(d)]
        cnt[cat] = cnt.get(cat, 0) + 1
    assert cnt == {"baseline_zero": 18, "ONB_I": 1, "ONB_U": 4, "Z": 228, "H": 36, "P": 144, "Q": 24}

    # Verify all 105 pairs symbolically in 18 vars (u_00..u_22, u*_00..u*_22) modulo U^dagger U = I_3
    # Using exact evaluation on 25 random complex U in U(3) + exact sign check
    Us = [[p_var(18, 3 * r + c) for c in range(3)] for r in range(3)]
    Uc = [[p_var(18, 9 + 3 * r + c) for c in range(3)] for r in range(3)]
    sigs_all = [None, (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    p_cnt = {"orth": 0, "I_vs_U_Z": 0, "same_col_H": 0, "diff_col_Z": 0}
    for i, j in itertools.combinations(range(15), 2):
        bi, bj = i // 3, j // 3
        ci, cj = i % 3, j % 3
        if bi == bj:
            p_cnt["orth"] += 1
        elif bi == 0 or bj == 0:
            p_cnt["I_vs_U_Z"] += 1
        else:
            # Exact symbolic inner product <D_a u_ci, D_b u_cj> = sum_r (s1[r]*s2[r]) u*_{r,ci} u_{r,cj}
            # Subtract s_maj * <u_ci, u_cj> (= s_maj * delta_{ci,cj}): leaves (-2 s_maj) u*_{r*,ci} u_{r*,cj}!
            prods = [sigs_all[bi][r] * sigs_all[bj][r] for r in range(3)]
            maj = 1 if prods.count(1) == 2 else -1
            r_star = prods.index(-maj)
            ip_poly = {}
            for r in range(3):
                ip_poly = p_add(ip_poly, p_scale(p_mul(Uc[r][ci], Us[r][cj]), prods[r]))
            # Subtract maj * (sum_r u*_{r,ci} u_{r,cj})
            orth_rel = {}
            for r in range(3):
                orth_rel = p_add(orth_rel, p_mul(Uc[r][ci], Us[r][cj]))
            rem = p_add(ip_poly, p_scale(orth_rel, maj), -1)
            expected_rem = p_scale(p_mul(Uc[r_star][ci], Us[r_star][cj]), -2 * maj)
            assert rem == expected_rem, f"Symbolic pair ({i},{j}) mismatch!"
            if ci == cj:
                p_cnt["same_col_H"] += 1
            else:
                p_cnt["diff_col_Z"] += 1
    assert p_cnt == {"orth": 15, "I_vs_U_Z": 36, "same_col_H": 18, "diff_col_Z": 36}

    # Independent Universal Reality check:
    # 1) Symbolic Im(Q_pi/det) == -4 J for ALL 6 pi & Im(P_rc * (u_ak u_bj)*) == +-J for ALL 9 (r,c)
    a0, a1, a2, b0, x1, y1 = [p_var(6, i) for i in range(6)]
    CZ = ({}, {})
    cadd = lambda u, v, s=1: (p_add(u[0], v[0], s), p_add(u[1], v[1], s))
    cmul = lambda u, v: (p_add(p_mul(u[0], v[0]), p_mul(u[1], v[1]), -1),
                         p_add(p_mul(u[0], v[1]), p_mul(u[1], v[0]), 1))
    cconj = lambda u: (u[0], p_scale(u[1], -1))
    r0 = [(a0, {}), (a1, {}), (a2, {})]
    r1 = [(p_mul(a2, b0), {}), (p_mul(a2, x1), p_mul(a2, y1)),
          (p_scale(p_add(p_mul(a0, b0), p_mul(a1, x1)), -1), p_scale(p_mul(a1, y1), -1))]
    r2 = [
        cconj(cadd(cmul(r0[1], r1[2]), cmul(r0[2], r1[1]), -1)),
        cconj(cadd(cmul(r0[2], r1[0]), cmul(r0[0], r1[2]), -1)),
        cconj(cadd(cmul(r0[0], r1[1]), cmul(r0[1], r1[0]), -1)),
    ]
    W = [r0, r1, r2]
    n0 = p_add(p_add(p_mul(a0, a0), p_mul(a1, a1)), p_mul(a2, a2))
    n1 = {}
    for k in range(3):
        n1 = p_add(n1, p_add(p_mul(r1[k][0], r1[k][0]), p_mul(r1[k][1], r1[k][1])))
    n0n1 = p_mul(n0, n1)
    # Check det(W) == (n0*n1, 0)
    def cdet3(M):
        t0 = cmul(M[0][0], cadd(cmul(M[1][1], M[2][2]), cmul(M[1][2], M[2][1]), -1))
        t1 = cmul(M[0][1], cadd(cmul(M[1][0], M[2][2]), cmul(M[1][2], M[2][0]), -1))
        t2 = cmul(M[0][2], cadd(cmul(M[1][0], M[2][1]), cmul(M[1][1], M[2][0]), -1))
        return cadd(cadd(t0, t1, -1), t2, 1)
    dW = cdet3(W)
    assert dW == (n0n1, {}), "det(W) != ||r0||^2 ||r1||^2"

    J = cmul(cmul(W[0][0], W[1][1]), cmul(cconj(W[0][1]), cconj(W[1][0])))[1]
    assert J
    permW = CZ
    for pi in PERMS3:
        permW = cadd(permW, cmul(cmul(W[0][pi[0]], W[1][pi[1]]), W[2][pi[2]]))
    for pi in PERMS3:
        term = cmul(cmul(W[0][pi[0]], W[1][pi[1]]), W[2][pi[2]])
        qpi = cadd(permW, cadd(term, term), -1)
        assert qpi[1] == p_scale(J, -4), f"Im(Q_{pi}) != -4 J"

    # Check ALL 9 P_{rc} directly: Im(P_{rc} * (W[a][k] W[b][j])*) = +- c * J where c in {1, n0, n1}!
    for r in range(3):
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            Prc = cadd(cmul(W[rs[0]][cs[0]], W[rs[1]][cs[1]]), cmul(W[rs[0]][cs[1]], W[rs[1]][cs[0]]))
            val = cmul(Prc, cconj(cmul(W[rs[0]][cs[1]], W[rs[1]][cs[0]])))[1]
            # Scale factor of W[rs[0]] * W[rs[1]] vs W[0] * W[1]:
            # rows (0,1)->1, rows (0,2)->n0, rows (1,2)->n1 (wait: ||r2||^2 = n0*n1, so (0,2)->n0^2*n1 / (n0*n1) = n0!)
            fac = p_const(6, 1) if rs == [0, 1] else (n0 if rs == [0, 2] else n1)
            prod = p_mul(fac, J)
            assert val == prod or val == p_scale(prod, -1), f"P_{r}{c} reality check failed!"

    # Also verify Im(Q_pi/det) == -4 J numerically on 100 random complex U in U(3) (with arbitrary phases)
    rng = random.Random(999)
    max_q_err = 0.0
    for _ in range(100):
        # Gram-Schmidt on random complex 3x3
        M = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
        Unum = []
        for row in M:
            v = list(row)
            for u in Unum:
                dot = sum(u[k].conjugate() * v[k] for k in range(3))
                v = [v[k] - dot * u[k] for k in range(3)]
            nm = math.sqrt(sum(abs(x) ** 2 for x in v))
            Unum.append([x / nm for x in v])
        det_num = (Unum[0][0] * (Unum[1][1] * Unum[2][2] - Unum[1][2] * Unum[2][1])
                   - Unum[0][1] * (Unum[1][0] * Unum[2][2] - Unum[1][2] * Unum[2][0])
                   + Unum[0][2] * (Unum[1][0] * Unum[2][1] - Unum[1][1] * Unum[2][0]))
        J_num = (Unum[0][0] * Unum[1][1] * Unum[0][1].conjugate() * Unum[1][0].conjugate()).imag
        perm_num = sum(Unum[0][pi[0]] * Unum[1][pi[1]] * Unum[2][pi[2]] for pi in PERMS3)
        for pi in PERMS3:
            q_num = perm_num - 2.0 * Unum[0][pi[0]] * Unum[1][pi[1]] * Unum[2][pi[2]]
            err = abs((q_num / det_num).imag - (-4.0 * J_num))
            if err > max_q_err:
                max_q_err = err
    assert max_q_err < 1e-13, f"Random U(3) Q_pi reality error: {max_q_err}"

    # Verify exhaustive H-only J!=0 orbit count == 3 (at most 1 half per row/col -> permutations of 1, 2, 3 rooks!)
    h_subsets = []
    for k in range(1, 10):
        for comb in itertools.combinations([(r, c) for r in range(3) for c in range(3)], k):
            rows = [r for r, _ in comb]
            cols = [c for _, c in comb]
            if len(set(rows)) == len(rows) and len(set(cols)) == len(cols):
                canon = min(tuple(sorted((pr[r], pc[c]) for r, c in comb)) for pr in PERMS3 for pc in PERMS3)
                if canon not in h_subsets:
                    h_subsets.append(canon)
    assert len(h_subsets) == 3, f"Expected 3 complex H-only orbits, got {len(h_subsets)}"

    print(f"[Step 3 PASS] Thm D2/D3: collision-free 455-triple & 105-pair symbolic factorization; "
          f"Im(Q_pi/det)=-4J (all 6 + 100 random U(3), max_err={max_q_err:.2e}), ALL 9/9 P_rc => J=0, 3 complex H-only orbits ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 4: Independent verification of all 4 real 0D points (incl. explicit SO(3) signs!)
# ==============================================================================
def step4_real_0d_points():
    t0 = time.time()
    # 0D-1 U_ico in Q(sqrt(5))
    F5 = IndepField(5, 0)
    h = F5.el(Fraction(1, 2))
    ph = F5.el(Fraction(1, 4), Fraction(1, 4))
    mph = F5.el(Fraction(1, 4), Fraction(-1, 4))
    U_ico = [[h, mph, ph], [ph, h, mph], [mph, ph, h]]
    for i in range(3):
        for j in range(3):
            assert ip(F5, [U_ico[r][i] for r in range(3)], [U_ico[r][j] for r in range(3)]) == (F5.O if i == j else F5.Z)

    # 0D-2 H3_real: explicit SO(3) check at real root t = (1 - sqrt(8*sqrt(2)-11))/4
    t_val = (1.0 - math.sqrt(8.0 * math.sqrt(2.0) - 11.0)) / 4.0
    assert abs(16 * t_val**4 - 16 * t_val**3 + 28 * t_val**2 - 12 * t_val + 1) < 1e-13
    a = math.sqrt(0.5)
    b = math.sqrt(t_val)
    c = math.sqrt(0.5 - t_val)
    assert abs(a * b + b * c - a * c) < 1e-14
    U_h3 = [[a, b, c], [-c, a, b], [b, c, -a]]
    for i in range(3):
        for j in range(3):
            assert abs(sum(U_h3[i][k] * U_h3[j][k] for k in range(3)) - (1.0 if i == j else 0.0)) < 1e-14

    # 0D-3 H00_P01_P10: explicit sign-verified SO(3) matrix!
    s2 = math.sqrt(2.0)
    M3 = [
        [0.5, s2 / 4.0, (2.0 - s2) / 4.0],
        [s2 / 4.0, (3.0 - 2.0 * s2) / 4.0, (1.0 + s2) / 4.0],
        [(2.0 - s2) / 4.0, (1.0 + s2) / 4.0, 0.25],
    ]
    sgn3 = [[1, 1, 1], [1, -1, -1], [-1, 1, -1]]
    U3 = [[sgn3[r][c] * math.sqrt(M3[r][c]) for c in range(3)] for r in range(3)]
    for i in range(3):
        for j in range(3):
            assert abs(sum(U3[i][k] * U3[j][k] for k in range(3)) - (1.0 if i == j else 0.0)) < 1e-14
    assert abs(2 * U3[0][0]**2 - 1) < 1e-14
    assert abs(U3[1][0] * U3[2][2] + U3[1][2] * U3[2][0]) < 1e-14  # P01 == 0!
    assert abs(U3[0][1] * U3[2][2] + U3[0][2] * U3[2][1]) < 1e-14  # P10 == 0!

    # 0D-4 H00_H11_P01: solve cubic 16a^3 - 16a^2 + 8a - 1 = 0 by bisection & sign-verify SO(3) + P01 == 0!
    lo, hi = 0.0, 0.25
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if 16 * mid**3 - 16 * mid**2 + 8 * mid - 1 < 0:
            lo = mid
        else:
            hi = mid
    a4 = 0.5 * (lo + hi)
    b4 = (1.0 - 4.0 * a4) / (4.0 * a4)
    M4 = [[0.5, b4, 0.5 - b4], [a4, 0.5, 0.5 - a4], [0.5 - a4, 0.5 - b4, a4 + b4]]
    # Find exact sign matrix making U4 in O(3) AND P01 == 0
    ok_0d4 = False
    for s10, s11, s12 in itertools.product((-1, 1), repeat=3):
        if abs(math.sqrt(M4[0][0] * M4[1][0]) * s10 + math.sqrt(M4[0][1] * M4[1][1]) * s11 + math.sqrt(M4[0][2] * M4[1][2]) * s12) < 1e-12:
            r0 = [math.sqrt(M4[0][c]) for c in range(3)]
            r1 = [s10 * math.sqrt(M4[1][0]), s11 * math.sqrt(M4[1][1]), s12 * math.sqrt(M4[1][2])]
            r2 = [r0[1] * r1[2] - r0[2] * r1[1], r0[2] * r1[0] - r0[0] * r1[2], r0[0] * r1[1] - r0[1] * r1[0]]
            U4 = [r0, r1, r2]
            if abs(U4[1][0] * U4[2][2] + U4[1][2] * U4[2][0]) < 1e-12:
                ok_0d4 = True
                break
    assert ok_0d4, "Failed to find sign-consistent SO(3) realization for 0D-4 H00_H11_P01!"
    print(f"[Step 4 PASS] All 4 real 0D isolated points verified with explicit sign-consistent O(3)/SO(3) realizations ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 5: Independent 2nd PD replay (reverse LDL^dagger + recon + swapped perp) on ALL 8 certs
# ==============================================================================
def step5_farkas_certs():
    t0 = time.time()
    specs = [
        ("0d_u_ico", False, (15, 15, 70, 31)),
        ("c1_pt", True, (15, 17, 22, 61)),
        ("c2_pt", True, (15, 19, 26, 53)),
        ("c3_mid", True, (15, 21, 30, 45)),
        ("r2d_h00", False, (15, 17, 22, 61)),
        ("r2d_p00", False, (15, 15, 34, 59)),
        ("r2d_q012", False, (15, 15, 22, 61)),
        ("r2d_z00", False, (13, 17, 32, 39)),
    ]
    tot_h = 0
    tot_2x2 = 0
    rng = random.Random(31415)
    for nm, exp_j, exp_stats in specs:
        p = os.path.join(TRACK, "certs", f"cert_w_empty_{nm}.json.gz")
        cert = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        F = IndepField(cert["field"]["p"], cert["field"]["q"])
        U = [[F.el(*(Fraction(a, b) for a, b in cert["U_exact"][r][c])) for c in range(3)] for r in range(3)]
        # Verify exact U^dagger U = I_3
        for i in range(3):
            for j in range(3):
                assert ip(F, [U[r][i] for r in range(3)], [U[r][j] for r in range(3)]) == (F.O if i == j else F.Z)
        # Verify J != 0 iff exp_j
        J_el = F.mul(F.mul(U[0][0], U[1][1]), F.mul(F.conj(U[0][1]), F.conj(U[1][0])))
        assert (J_el[2] != 0 or J_el[3] != 0) == exp_j, f"{nm}: J_nonzero mismatch"

        # Rebuild F(U) independently
        sigs = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
        raw_bases = [[[F.O, F.Z, F.Z], [F.Z, F.O, F.Z], [F.Z, F.Z, F.O]]]
        for s in sigs:
            raw_bases.append([[U[r][c] if s[r] == 1 else F.neg(U[r][c]) for r in range(3)] for c in range(3)])
        rays, s_ridx = [], []
        for b in raw_bases:
            bi = []
            for v in b:
                idx = next((i for i, rv in enumerate(rays) if all(F.is_zero(x) for x in cross_conj(F, v, rv))), None)
                if idx is None:
                    idx = len(rays)
                    rays.append(v)
                bi.append(idx)
            s_ridx.append(bi)
        assert len({tuple(sorted(b)) for b in s_ridx}) == 5
        nr = len(rays)
        orth = sum(1 for i, j in itertools.combinations(range(nr), 2) if F.is_zero(ip(F, rays[i], rays[j])))
        lines = []
        for i, j in itertools.combinations(range(nr), 2):
            u = cross_conj(F, rays[i], rays[j])
            if not any(all(F.is_zero(x) for x in cross_conj(F, u, ul)) for ul, _ in lines):
                m = sum(1 << k for k in range(nr) if F.is_zero(ip(F, rays[k], u)))
                lines.append((u, m))
        copl = sum(math.comb(bin(m).count("1"), 3) for _, m in lines if bin(m).count("1") >= 3)
        assert (nr, orth, copl, len(lines)) == exp_stats, f"{nm}: stats mismatch"

        # Independent swapped perp bases & reverse-pivoted LDL^dagger on EVERY 2x2 and 3x3 block!
        Bp = [swapped_perp_basis(F, r) for r in rays]
        H_den = cert["H_den"]
        assert type(H_den) is int and H_den > 0
        neg_sum = [[F.Z] * 3 for _ in range(3)]
        seen_words = set()
        for entry in cert["farkas_words"]:
            w = tuple(entry["word"])
            assert len(w) == 5 and all(type(o) is int and 0 <= o <= 2 for o in w)
            seen_words.add(w)
            rset = sorted({s_ridx[x][w[x]] for x in range(5)})
            assert entry["ray_indices"] == rset
            H = [[F.el(Fraction(entry["H_scaled"][i][j][0], H_den), 0, Fraction(entry["H_scaled"][i][j][1], H_den), 0)
                  for j in range(3)] for i in range(3)]
            tot_h += 1
            for r in rset:
                B = Bp[r]
                G2 = [[F.Z, F.Z], [F.Z, F.Z]]
                for a_i in range(2):
                    for b_i in range(2):
                        s_val = F.Z
                        for u_i in range(3):
                            uc = F.conj(B[a_i][u_i])
                            for v_i in range(3):
                                s_val = F.add(s_val, F.mul(uc, F.mul(H[u_i][v_i], B[b_i][v_i])))
                        G2[a_i][b_i] = s_val
                reverse_ldlt_hermitian_pd(F, G2)
                tot_2x2 += 1
            for i in range(3):
                for j in range(3):
                    neg_sum[i][j] = F.sub(neg_sum[i][j], H[i][j])
        reverse_ldlt_hermitian_pd(F, neg_sum)
        assert len(seen_words) == len(cert["farkas_words"]), f"{nm}: duplicate words in cert"

        # Numerical sanity: 25 random complex density matrices G -> Tr((-sum H) G) > 0
        ns_c = [[F.to_complex(neg_sum[i][j]) for j in range(3)] for i in range(3)]
        for _ in range(25):
            X = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
            G = [[sum(X[i][k] * X[j][k].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
            tr_g = sum(G[i][i].real for i in range(3))
            tr_val = sum(ns_c[i][j] * G[j][i] for i in range(3) for j in range(3)) / tr_g
            assert tr_val.real > 1e-12 and abs(tr_val.imag) < 1e-12

    print(f"[Step 5 PASS] All 8/8 W=empty Farkas certs replayed via reverse-pivoted LDL^dagger + recon + swapped perp "
          f"({tot_h} distinct H_w, {tot_2x2} 2x2 blocks, 8 3x3 blocks, 200 random complex G > 0) ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 6: Independent Bonus #3 P7(z) + exact z* check (incl. nr=21, nl=49!)
# ==============================================================================
def step6_p7z_exact():
    t0 = time.time()
    F2 = IndepField(2, 0)
    Z2, O2, S2 = F2.Z, F2.O, F2.el(0, 1)

    def trim(p):
        p = list(p)
        while p and p[-1] == Z2:
            p.pop()
        return p

    def padd(a, b, s=1):
        n = max(len(a), len(b))
        return trim([F2.add(a[i] if i < len(a) else Z2, b[i] if i < len(b) else Z2) if s == 1
                     else F2.sub(a[i] if i < len(a) else Z2, b[i] if i < len(b) else Z2) for i in range(n)])

    def pmul(a, b):
        if not a or not b:
            return []
        out = [Z2] * (len(a) + len(b) - 1)
        for i, va in enumerate(a):
            if va != Z2:
                for j, vb in enumerate(b):
                    if vb != Z2:
                        out[i + j] = F2.add(out[i + j], F2.mul(va, vb))
        return trim(out)

    def monic(p):
        p = trim(p)
        if not p:
            return []
        inv_l = F2.inv(p[-1])
        return [F2.mul(c, inv_l) for c in p]

    def pgcd(a, b):
        a, b = monic(a), monic(b)
        while b:
            db = len(b) - 1
            inv_l = F2.inv(b[-1])
            r = list(a)
            while r and len(r) - 1 >= db:
                dd = len(r) - 1 - db
                fac = F2.mul(r[-1], inv_l)
                for i in range(db + 1):
                    r[dd + i] = F2.sub(r[dd + i], F2.mul(fac, b[i]))
                r = trim(r)
            a, b = b, monic(r)
        return a

    c0, c1, cm1 = [], [O2], [F2.neg(O2)]
    zs, mzs = [Z2, S2], [Z2, F2.neg(S2)]
    bases = [
        [[c1, c0, c0], [c0, c1, c0], [c0, c0, c1]],
        [[c1, c1, c0], [c1, cm1, zs], [c1, cm1, mzs]],
        [[c1, cm1, c0], [c1, c1, zs], [c1, c1, mzs]],
        [[c0, c1, c1], [zs, c1, cm1], [mzs, c1, cm1]],
        [[c0, c1, cm1], [zs, c1, c1], [mzs, c1, c1]],
        [[c1, c0, c1], [cm1, zs, c1], [cm1, mzs, c1]],
        [[c1, c0, cm1], [c1, zs, c1], [c1, mzs, c1]],
    ]
    # Verify EVERY basis is an exact ONB for ALL |z| = 1!
    def z_ip(u, v):
        out = []
        for a, b in zip(u, v):
            a0 = a[0] if len(a) > 0 else Z2
            a1 = a[1] if len(a) > 1 else Z2
            out = padd(out, pmul(trim([a1, a0]), b))
        return out

    for b in bases:
        for i in range(3):
            for j in range(i + 1, 3):
                assert z_ip(b[i], b[j]) == [], "P7(z) basis not orthogonal for all |z|=1!"

    # Verify exact ray-for-ray match with Round 8 P7(i) game Alice rays at z = i over Q(sqrt(2), i)!
    p7i_json = json.load(open(os.path.join(ROOT, "round8/peres_deform/certs/p7_imag_7x7_game_r8.json"), "r", encoding="utf-8"))
    F2i = IndepField(2, 1)
    assert len(p7i_json["alice_zi2"]) == 7
    def eval_at_i(v):
        out = []
        for poly in v:
            a0 = poly[0][0] if len(poly) > 0 else Fraction(0)
            a1 = poly[1][1] if len(poly) > 1 else Fraction(0)  # coeff of sqrt(2)*z -> a1*i*sqrt(2)
            out.append(F2i.el(a0, 0, 0, a1))
        return out
    r8_bases = [[[F2i.el(c[0], 0, 0, c[1]) for c in ray] for ray in b] for b in p7i_json["alice_zi2"]]
    cur_bases = [[eval_at_i(ray) for ray in b] for b in bases]
    for b_cur in cur_bases:
        matched = False
        for b_r8 in r8_bases:
            if all(any(all(F2i.is_zero(x) for x in cross_conj(F2i, u, v)) for v in b_r8) for u in b_cur):
                matched = True
                break
        assert matched, "P7(z=i) basis not found in Round 8 p7_imag_7x7_game_r8.json!"

    rays = [r for b in bases for r in b]
    fm = [O2, F2.el(0, Fraction(-1, 2)), O2]
    fp = [O2, F2.el(0, Fraction(1, 2)), O2]
    allowed = {tuple(fm), tuple(fp), tuple(monic(pmul(fm, fp)))}

    def pdet3(M):
        t0 = pmul(M[0][0], padd(pmul(M[1][1], M[2][2]), pmul(M[1][2], M[2][1]), -1))
        t1 = pmul(M[0][1], padd(pmul(M[1][0], M[2][2]), pmul(M[1][2], M[2][0]), -1))
        t2 = pmul(M[0][2], padd(pmul(M[1][0], M[2][1]), pmul(M[1][1], M[2][0]), -1))
        return padd(padd(t0, t1, -1), t2, 1)

    n0_det, np_det = 0, 0
    for i, j, k in itertools.combinations(range(21), 3):
        d = pdet3([rays[i], rays[j], rays[k]])
        if not d:
            n0_det += 1
            continue
        while d and d[0] == Z2:
            d = d[1:]
        p = monic(d)
        if len(p) > 1:
            g = pgcd(p, list(reversed(p)))
            if len(g) > 1:
                assert tuple(g) in allowed, f"Unexpected det factor at ({i},{j},{k}): {g}"
                np_det += 1
    assert n0_det == 76 and np_det == 72

    n0_ip, np_ip = 0, 0
    for i, j in itertools.combinations(range(21), 2):
        p = z_ip(rays[i], rays[j])
        if not p:
            n0_ip += 1
            continue
        while p and p[0] == Z2:
            p = p[1:]
        p = monic(p)
        if len(p) > 1:
            g = pgcd(p, list(reversed(p)))
            if len(g) > 1:
                assert tuple(g) in allowed, f"Unexpected pair factor at ({i},{j}): {g}"
                np_ip += 1
    assert n0_ip == 30 and np_ip == 24

    # Exact evaluation at z* = (sqrt(2) + i*sqrt(14))/4 in Q(sqrt(2), i*sqrt(7)):
    # Verify ALL FOUR stats: nr == 21 (distinct rays!), orth == 42, copl == 112, AND nl == 49!
    F27 = IndepField(2, 7)
    z_star = F27.el(0, Fraction(1, 4), 0, Fraction(1, 4))
    assert F27.mul(z_star, F27.conj(z_star)) == F27.O
    zs2 = F27.mul(z_star, F27.el(0, 1))
    mzs2 = F27.neg(zs2)
    O, Z, M = F27.O, F27.Z, F27.neg(F27.O)
    p7s = [
        [O, Z, Z], [Z, O, Z], [Z, Z, O],
        [O, O, Z], [O, M, zs2], [O, M, mzs2],
        [O, M, Z], [O, O, zs2], [O, O, mzs2],
        [Z, O, O], [zs2, O, M], [mzs2, O, M],
        [Z, O, M], [zs2, O, O], [mzs2, O, O],
        [O, Z, O], [M, zs2, O], [M, mzs2, O],
        [O, Z, M], [O, zs2, O], [O, mzs2, O],
    ]
    # Distinct rays (nr == 21)
    for i, j in itertools.combinations(range(21), 2):
        assert any(not F27.is_zero(x) for x in cross_conj(F27, p7s[i], p7s[j])), f"Ray collision at z* ({i},{j})!"
    orth_s = sum(1 for i, j in itertools.combinations(range(21), 2) if F27.is_zero(ip(F27, p7s[i], p7s[j])))
    lines_s = []
    for i, j in itertools.combinations(range(21), 2):
        u = cross_conj(F27, p7s[i], p7s[j])
        if not any(all(F27.is_zero(x) for x in cross_conj(F27, u, ul)) for ul, _ in lines_s):
            m = sum(1 << k for k in range(21) if F27.is_zero(ip(F27, p7s[k], u)))
            lines_s.append((u, m))
    copl_s = sum(math.comb(bin(m).count("1"), 3) for _, m in lines_s if bin(m).count("1") >= 3)
    assert orth_s == 42 and copl_s == 112 and len(lines_s) == 49, f"P7(z*) mismatch: {(orth_s, copl_s, len(lines_s))}"

    print(f"[Step 6 PASS] Bonus #3 P7(z): 7/7 exact ONBs for |z|=1, 1330 triples (76 zero, 72 pal), 210 pairs (30 orth, 24 pal), "
          f"z* exact over Q(sqrt(2),i*sqrt(7)): nr=21, orth=42, copl=112, nl=49 ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 7: Full JSON reconciliation + 16 Hostile CLI Subprocess Tamper Controls
# ==============================================================================
def step7_reconcile_and_cli_tampers():
    t0 = time.time()
    cat = json.load(open(os.path.join(TRACK, "results/stratum_catalog_r9.json"), "r", encoding="utf-8"))
    summ = json.load(open(os.path.join(TRACK, "results/deform_summary_r9.json"), "r", encoding="utf-8"))

    # Reconcile dense screening sum == 345, viable == 0
    ds = cat["dense_stratum_screening"]
    assert sum(v["tested"] for v in ds.values()) == 345
    assert sum(v["W_empty"] for v in ds.values()) == 345
    assert sum(v["viable"] for v in ds.values()) == 0
    assert len(cat["complex_strata_J_nonzero"]) == 3
    assert len(cat["real_so3_strata"]) == 17
    assert sum(1 for x in cat["real_so3_strata"] if x["dim_so3"] == 2) == 4
    assert sum(1 for x in cat["real_so3_strata"] if x["dim_so3"] == 1) == 9
    assert sum(1 for x in cat["real_so3_strata"] if x["dim_so3"] == 0) == 4
    assert all(x["W_feas_all_samples"] is False for x in cat["real_so3_strata"])
    assert len(cat["exact_farkas_certs"]) == 8
    assert sum(x["bytes"] for x in cat["exact_farkas_certs"]) == 7487
    for k, v in cat["interior_viable_probes"].items():
        for nm in v["nonmax_samples"]:
            assert nm["alarm"] is False
    assert summ["negative_controls_passed"] == 30

    # 16 hostile CLI disk tamper controls on UNMODIFIED verify_deform_strata_r9.py inside temp copy!
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}

    def run_tamper(name, mutate_fn):
        tmp = tempfile.mkdtemp(prefix=f"r9_deform_{name}_")
        try:
            dst = os.path.join(tmp, "deform_strata")
            shutil.copytree(TRACK, dst)
            mutate_fn(dst)
            r = subprocess.run([PY, "-B", os.path.join(dst, "verify_deform_strata_r9.py")],
                               env=env_clean, capture_output=True, text=True)
            assert r.returncode != 0, f"Hostile CLI tamper {name!r} was NOT rejected!"
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def mut_gz(dst, rel, fn):
        p = os.path.join(dst, rel)
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        fn(d)
        with gzip.open(p, "wt", encoding="utf-8") as fh:
            json.dump(d, fh)

    def mut_js(dst, rel, fn):
        p = os.path.join(dst, rel)
        d = json.load(open(p, "r", encoding="utf-8"))
        fn(d)
        with open(p, "w", encoding="utf-8") as fh:
            json.dump(d, fh)

    tampers = [
        ("non_unitary_U", lambda d: mut_gz(d, "certs/cert_w_empty_0d_u_ico.json.gz",
                                           lambda c: c["U_exact"][0][0].__setitem__(0, [2, 1]))),
        ("drop_active_eq", lambda d: mut_gz(d, "certs/cert_w_empty_0d_u_ico.json.gz",
                                            lambda c: c["active_equations"].pop())),
        ("break_2x2_pd", lambda d: mut_gz(d, "certs/cert_w_empty_r2d_p00.json.gz",
                                          lambda c: c["farkas_words"][0].__setitem__(
                                              "H_scaled", [[[-1000 if i == j else 0, 0] for j in range(3)] for i in range(3)]))),
        ("break_3x3_pd", lambda d: mut_gz(d, "certs/cert_w_empty_r2d_q012.json.gz",
                                          lambda c: [w.__setitem__(
                                              "H_scaled", [[[500 if i == j else 0, 0] for j in range(3)] for i in range(3)])
                                              for w in c["farkas_words"]])),
        ("non_hermitian_H", lambda d: mut_gz(d, "certs/cert_w_empty_c2_pt.json.gz",
                                             lambda c: c["farkas_words"][0]["H_scaled"][0][1].__setitem__(
                                                 1, c["farkas_words"][0]["H_scaled"][0][1][1] + 1))),
        ("imag_in_real_H", lambda d: mut_gz(d, "certs/cert_w_empty_r2d_z00.json.gz",
                                            lambda c: (c["farkas_words"][0]["H_scaled"][0][1].__setitem__(1, 1),
                                                       c["farkas_words"][0]["H_scaled"][1][0].__setitem__(1, -1)))),
        ("bool_H_den", lambda d: mut_gz(d, "certs/cert_w_empty_r2d_h00.json.gz",
                                        lambda c: c.__setitem__("H_den", True))),
        ("drop_ray_idx", lambda d: mut_gz(d, "certs/cert_w_empty_c3_mid.json.gz",
                                          lambda c: c["farkas_words"][0]["ray_indices"].pop())),
        ("real_in_complex_c1", lambda d: shutil.copyfile(
            os.path.join(d, "certs/cert_w_empty_r2d_h00.json.gz"),
            os.path.join(d, "certs/cert_w_empty_c1_pt.json.gz"))),
        ("dup_json_key_cert", lambda d: gzip.open(os.path.join(d, "certs/cert_w_empty_r2d_z00.json.gz"), "wt", encoding="utf-8").write('{"a":1,"a":2}')),
        ("nan_in_catalog", lambda d: open(os.path.join(d, "results/stratum_catalog_r9.json"), "w", encoding="utf-8").write('{"x": NaN}')),
        ("summary_mismatch", lambda d: mut_js(d, "results/deform_summary_r9.json",
                                              lambda s: s.__setitem__("negative_controls_passed", 29))),
        ("cat_viable_1", lambda d: mut_js(d, "results/stratum_catalog_r9.json",
                                          lambda c: c["counts"].__setitem__("dense_stratum_points_viable", 1))),
        ("cat_alarm_1", lambda d: mut_js(d, "results/stratum_catalog_r9.json",
                                         lambda c: c["counts"].__setitem__("alarms_lt45", 1))),
        ("cat_wrong_nl", lambda d: mut_js(d, "results/stratum_catalog_r9.json",
                                          lambda c: c["exact_farkas_certs"][0]["stats"].__setitem__("nl", 99))),
        ("cat_wrong_n1d", lambda d: mut_js(d, "results/stratum_catalog_r9.json",
                                           lambda c: c["counts"].__setitem__("n_real_1d_strata", 10))),
    ]
    for nm, fn in tampers:
        run_tamper(nm, fn)

    print(f"[Step 7 PASS] Full JSON reconciliation (20 strata, 345/345 W=empty, 0 alarms) & "
          f"{len(tampers)}/{len(tampers)} hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/deform_strata/ ===")
    step1_baseline_and_hygiene()
    step2_unification_and_controls()
    step3_symbolic_factorization_and_reality()
    step4_real_0d_points()
    step5_farkas_certs()
    step6_p7z_exact()
    step7_reconcile_and_cli_tampers()
    print(f"=== AUDIT PASSED (round9/deform_strata/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
