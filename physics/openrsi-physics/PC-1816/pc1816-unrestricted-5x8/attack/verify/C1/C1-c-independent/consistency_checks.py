#!/usr/bin/env python3
"""Consistency and sanity checks around the independent lower-bound re-check.

1. (exact) The 11-setting construction in followup/real-analogue-game.json, read
   at G = I/3 (maximally entangled state, real Bob vectors): for every Bob setting
   compute the weighted words it excludes; each excluded set must have weight <= 4
   and must NOT be separated by any certificate (G = I/3 lies in the polytope, so
   a separating K would contradict a realized setting).  The union must be all 39.
2. (numerical sanity) exact PSD-on-plane/line tests of lb_indep.py versus
   floating-point eigenvalues of the compressed form, on random integer K.
3. (numerical sanity) real-part reduction: for random complex mixed states on
   C^3 (x) C^d and random complex POVMs, a^T Re(sigma_b) a / a.a equals the joint
   probability, Re(sigma_b) is PSD, and sum_b Re(sigma_b) = Re(rho_A).
"""
import json
import runpy
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = sys.path[0]
sys.argv = ["lb_indep.py", HERE + "/logs/lb_indep_rerun_inside_consistency.json"]
ns = runpy.run_path(HERE + "/lb_indep.py", run_name="lb_indep_mod")
WORDS, WT, KILL, MASKS, SUBS = ns["WORDS"], ns["WT"], ns["KILL"], ns["MASKS"], ns["SUBS"]
all_words, dot, eligible, separated = ns["all_words"], ns["dot"], ns["eligible"], ns["separated"]
psd_on_plane, psd_on_line, rays, vertices = ns["psd_on_plane"], ns["psd_on_line"], ns["rays"], ns["vertices"]
OUT = {}

# ------------------------------------------------------------------ 1. construction
game = json.load(open(HERE + "/../../../../followup/real-analogue-game.json"))
assert game["state"] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
# G = I/3 is inside the H polytope (strictly): check against the exact inequalities
G = [Fr(1, 3)] * 3 + [Fr(0)] * 3
assert all(sum(r[j] * G[j] for j in range(6)) > 0 for r in ns["INEQ"])
per_setting = []
covered = set()
covered_all = set()
for y, setting in enumerate(game["bob"]):
    vecs = [tuple(e["vector"]) for e in setting]
    # sum of effects is exactly I (so it is a POVM)
    S = [[sum(Fr(*e["weight"]) * e["vector"][i] * e["vector"][j] for e in setting) for j in range(3)] for i in range(3)]
    assert S == [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    excl = [i for i, w in enumerate(WORDS) if all(any(dot(v, a) == 0 for a in w) for v in vecs)]
    excl_all = [w for w in all_words if all(any(dot(v, a) == 0 for a in w) for v in vecs)]
    wt = sum(WT[i] for i in excl)
    sep = separated(eligible(excl), MASKS) if excl else False
    per_setting.append({"setting": y, "outcomes": len(vecs), "weighted_words_excluded": len(excl),
                        "weight_excluded": wt, "separated_by_some_certificate": sep,
                        "all_words_excluded": len(excl_all)})
    assert wt <= 4 and not sep
    covered |= set(excl)
    covered_all |= set(excl_all)
OUT["construction_per_setting"] = per_setting
OUT["construction_weight_sum"] = sum(p["weight_excluded"] for p in per_setting)
OUT["construction_covers_all_39_weighted"] = len(covered) == len(WORDS)
OUT["construction_covers_all_243_words"] = len(covered_all) == 243
assert OUT["construction_covers_all_39_weighted"] and OUT["construction_covers_all_243_words"]

# ------------------------------------------------------------------ 2. PSD tests vs floats
rng = np.random.default_rng(20261206)
mism = 0
ntest = 0
for _ in range(4000):
    k = [int(x) for x in rng.integers(-30, 31, size=6)]
    K = ((k[0], k[3], k[4]), (k[3], k[1], k[5]), (k[4], k[5], k[2]))
    Kf = np.array(K, dtype=float)
    a = rays[int(rng.integers(0, len(rays)))]
    af = np.array(a, dtype=float)
    # orthonormal basis of a^perp
    q, _ = np.linalg.qr(np.column_stack([af, rng.normal(size=3), rng.normal(size=3)]))
    U = q[:, 1:]
    ev = np.linalg.eigvalsh(U.T @ Kf @ U)
    if abs(ev.min()) < 1e-9:
        continue
    ntest += 1
    mism += (ev.min() > 0) != psd_on_plane(K, a)
OUT["plane_psd_test_vs_eigvals_trials"] = ntest
OUT["plane_psd_test_vs_eigvals_mismatches"] = int(mism)
assert mism == 0

# ------------------------------------------------------------------ 3. real-part reduction
def rand_psd(n, rank):
    A = rng.normal(size=(n, rank)) + 1j * rng.normal(size=(n, rank))
    return A @ A.conj().T


maxerr, minev, sumerr = 0.0, np.inf, 0.0
for trial in range(300):
    d = int(rng.integers(2, 6))
    rho = rand_psd(3 * d, int(rng.integers(1, 3 * d + 1)))
    rho /= np.trace(rho).real
    nb = int(rng.integers(2, 7))
    A = [rand_psd(d, int(rng.integers(1, d + 1))) for _ in range(nb)]
    A[0] = A[0] + rand_psd(d, d)          # make sum_b A_b invertible
    Ssum = sum(A)
    w, V = np.linalg.eigh(Ssum)
    Sm = V @ np.diag(w ** -0.5) @ V.conj().T
    F = [Sm @ X @ Sm for X in A]
    assert np.allclose(sum(F), np.eye(d))
    r4 = rho.reshape(3, d, 3, d)
    rhoA = np.einsum("ijkj->ik", r4)
    sig = [np.einsum("ijkl,lj->ik", r4, Fb) for Fb in F]   # tr_B[rho (1 x F_b)]
    Rs = [s.real for s in sig]
    sumerr = max(sumerr, np.abs(sum(Rs) - rhoA.real).max())
    for R in Rs:
        minev = min(minev, np.linalg.eigvalsh((R + R.T) / 2).min())
    for a in rays:
        af = np.array(a, dtype=float)
        E = np.outer(af, af) / af.dot(af)
        for Fb, R in zip(F, Rs):
            p = np.trace(rho @ np.kron(E, Fb)).real
            maxerr = max(maxerr, abs(p - af @ R @ af / af.dot(af)))
OUT["realpart_trials"] = 300
OUT["realpart_max_prob_error"] = float(maxerr)
OUT["realpart_min_eig_Re_sigma"] = float(minev)
OUT["realpart_max_sum_error"] = float(sumerr)
assert maxerr < 1e-12 and minev > -1e-12 and sumerr < 1e-12

with open(HERE + "/logs/consistency_checks.json", "w") as f:
    json.dump(OUT, f, indent=1)
print(json.dumps(OUT, indent=1))
