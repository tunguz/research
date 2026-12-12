"""Extra stress tests for C2 (independent code).
  B2  semi-analytic vs direct-C^3 Monte Carlo on frames WITH sizeable bad sets
      (perturbed extremal frames; z-scores use the semi-analytic value for the s.e.)
  F   adversarial search with a smoothed surrogate (gradient signal even when the bad
      set is empty), random starts, k = 3..10, r/s1 from 0.01 to 0.3; exact re-evaluation
      of the optimum by the semi-analytic routine and by direct Monte Carlo.
Run: python run_checks2.py B2 F
"""
import json
import os
import sys
import time
import multiprocessing as mp
import numpy as np
from scipy.optimize import minimize

import badset as bs
from run_checks import _params_to_frame, _frame_to_params, dump

HERE = os.path.dirname(os.path.abspath(__file__))


def part_B2():
    rng = np.random.default_rng(781001)
    pts = bs.hemisphere_points(400_000, np.random.default_rng(781002))
    rays = bs.qubit_rays(pts)
    rows = []
    for trial in range(40):
        s = np.array([1.0, [1.0, 0.5, 0.1, 0.06][trial % 4], [0.05, 0.02, 0.1, 0.2][(trial // 4) % 4]])
        s[1] = max(s[1], s[2])
        k = [3, 4, 6, 8][(trial // 2) % 4]
        noise = [0.0, 0.01, 0.03, 0.1, 0.3][trial % 5]
        x = _frame_to_params(bs.extremal_z_frame(s), s, k, rng, noise)
        V = _params_to_frame(x, k, s)
        p, q, h, _ = bs.frame_data(V)
        b_sa = bs.semi_analytic_bad(p, q, h, 8192)
        Md = bs.majority_matrix(V, rays)
        b_mc = float(np.mean(~np.any(Md, axis=1)))
        g = pts @ h.T - (q / p)[None, :]
        safe = np.all(np.abs(g) > 1e-9, axis=1)
        mism = int(np.sum(((g > 0) != Md)[safe]))
        se = float(np.sqrt(max(b_sa * (1 - b_sa), 1e-300) / len(pts)))
        zsc = (b_mc - b_sa) / se if b_sa > 0 else (0.0 if b_mc == 0 else np.inf)
        rows.append(dict(s=s.tolist(), k=k, noise=noise, b_sa=b_sa, b_mc=b_mc, z=float(zsc), mism=mism,
                         ratio_sa=float(b_sa / (2 * s[2] / s[0]))))
    out = dict(rows=rows, max_abs_z=max(abs(r["z"]) for r in rows), mismatches=sum(r["mism"] for r in rows),
               max_ratio=max(r["ratio_sa"] for r in rows), n_nonempty=sum(r["b_sa"] > 0 for r in rows))
    dump("B2", out)
    return out


def _surrogate(x, k, s, pts, tau):
    M = (x[:3 * k] + 1j * x[3 * k:]).reshape(3, k)
    try:
        V = bs.filtered_frame(bs.isometrize(M), s)
    except Exception:
        return 0.0
    if not np.all(np.isfinite(V)):
        return 0.0
    w1, w2 = V[:, 0], V[:, 1]
    P = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                  np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(V[:, 2]) ** 2
    G = pts @ P.T - q[None, :]                     # p_i n.h_i - q_i
    F = tau * np.log(np.sum(np.exp((G - G.max(axis=1, keepdims=True)) / tau), axis=1)) + G.max(axis=1)
    return -float(np.mean(1.0 / (1.0 + np.exp(np.clip(F / tau, -60, 60))))) / (2 * s[2] / s[0])


def _jobF(args):
    jid, s, k, seed = args
    s = np.asarray(s, float)
    rng = np.random.default_rng(seed)
    pts = bs.hemisphere_points(4000, np.random.default_rng(seed + 7))
    x = rng.normal(size=6 * k)
    t0 = time.time()
    for tau_rel in (0.3, 0.1, 0.03, 0.01, 0.003):
        tau = tau_rel * s[2]
        r = minimize(_surrogate, x, args=(k, s, pts, tau), method="L-BFGS-B", options=dict(maxiter=300))
        x = r.x
    V = _params_to_frame(x, k, s)
    p, q, h, _ = bs.frame_data(V)
    b = bs.semi_analytic_bad(p, q, h, 8192)
    big = bs.hemisphere_points(300_000, np.random.default_rng(seed + 11))
    b_mc = bs.mc_bad(V, bs.qubit_rays(big))
    bound = 2 * s[2] / s[0]
    return dict(job=jid, s=s.tolist(), k=k, seed=seed, ratio_sa=float(b / bound), ratio_mc=float(b_mc / bound),
                b_sa=b, b_mc=b_mc, seconds=time.time() - t0)


def part_F(nproc=2):
    spectra = [[1, 1, 0.01], [1, 1, 0.05], [1, 1, 0.1], [1, 1, 0.3], [1, 0.5, 0.05], [1, 0.3, 0.1],
               [1, 0.1, 0.05], [1, 0.05, 0.05], [1, 0.7, 0.2], [1, 0.4, 0.3]]
    jobs = []
    jid = 0
    for s in spectra:
        for k in (3, 4, 5, 6, 8, 10):
            jobs.append((jid, s, k, 991000 + 31 * jid))
            jid += 1
    rows = []
    with mp.get_context("spawn").Pool(nproc) as pool:
        for r in pool.imap_unordered(_jobF, jobs):
            rows.append(r)
            print("F job %3d k=%2d s=%s ratio_sa=%.4f ratio_mc=%.4f (%.0fs)" % (
                r["job"], r["k"], r["s"], r["ratio_sa"], r["ratio_mc"], r["seconds"]), flush=True)
            dump("F", dict(partial=True, rows=rows))
    out = dict(partial=False, njobs=len(jobs), rows=sorted(rows, key=lambda r: r["job"]),
               max_ratio_sa=max(r["ratio_sa"] for r in rows), max_ratio_mc=max(r["ratio_mc"] for r in rows),
               note="ratio = b / (2 s3/s1); theorem: ratio <= 1")
    dump("F", out)
    return out


if __name__ == "__main__":
    for prt in sys.argv[1:] or ["B2", "F"]:
        t0 = time.time()
        out = globals()["part_" + prt]()
        summ = {k: v for k, v in out.items() if k not in ("rows",)}
        print("PART", prt, "(%.1fs)" % (time.time() - t0), json.dumps(summ, default=str)[:1500], flush=True)
