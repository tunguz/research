"""NUMERICAL double-check (two solvers) that every word of the 4 'material' Alice 4-subsets is
individually excludable by some Bob POVM at Phi_3, with residual and eigenvalue diagnostics."""
import json, numpy as np, cvxpy as cp
from itertools import product
from scope_exact import build_library, to_complex
rays, bases = build_library()
def solve(word, solver):
    mats, total, cons = [], 0, []
    for r in sorted(set(word)):
        nvec = np.conj(to_complex(rays[r])); nvec /= np.linalg.norm(nvec)
        Q = np.linalg.svd(nvec.reshape(1, 3))[2].conj().T[:, 1:]
        M = cp.Variable((2, 2), hermitian=True); cons.append(M >> 0); mats.append((M, Q)); total = total + Q @ M @ Q.conj().T
    t = cp.Variable()
    # maximize the smallest eigenvalue margin of the decomposition is not needed; minimise residual instead
    prob = cp.Problem(cp.Minimize(cp.norm(total - np.eye(3), 'fro')), cons)
    prob.solve(solver=solver)
    S = sum(Q @ M.value @ Q.conj().T for M, Q in mats)
    mineig = min(np.linalg.eigvalsh((M.value + M.value.conj().T) / 2).min() for M, Q in mats)
    # zero-probability check of every effect against its plane ray (by construction) and residual
    return prob.status, float(np.linalg.norm(S - np.eye(3))), float(mineig)
out = {}
for S in [[0, 10, 13, 14], [0, 11, 12, 15], [0, 16, 19, 20], [0, 17, 18, 21]]:
    worst = {"CLARABEL": 0.0, "SCS": 0.0}; minev = {"CLARABEL": 1.0, "SCS": 1.0}; stat = {}
    for w in product(*[bases[z] for z in S]):
        for sv in ("CLARABEL", "SCS"):
            st, res, me = solve(w, sv)
            worst[sv] = max(worst[sv], res); minev[sv] = min(minev[sv], me); stat[st] = stat.get(st, 0) + 1
    out[str(S)] = {"max_residual": worst, "min_eig_of_blocks": minev, "statuses": stat}
    print(S, out[str(S)], flush=True)
json.dump(out, open("logs/material4_check.json", "w"), indent=1)
