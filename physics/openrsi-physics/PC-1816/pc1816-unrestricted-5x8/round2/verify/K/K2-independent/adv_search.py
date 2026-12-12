"""Adversarial maximization of mu_H(B) / (s3/s1) over rank-one POVM frames (claim K2).

Independent of the track: own parametrization (QR isometry of a random complex K x 3
matrix), own integrator (latitude circles, badset.py), own optimizers (scipy Nelder-Mead
with random and E-seeded starts, differential evolution for K <= 4), own seeds.
The best frame of every (spectrum, K) is re-evaluated with adaptive quad and Monte Carlo.
Checkpoints: results/adv_search_<tag>.json after every (spectrum, K).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
import sys
import json
import time
import numpy as np
from scipy import optimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import frame_from_x, frame_stats, mu_H_gl, mu_H_quad, mu_H_mc, E_frame  # noqa: E402

SPECTRA = {
    "ss_005": (1.0, 1.0, 0.05),
    "ss_020": (1.0, 1.0, 0.20),
    "v5x8": (1.0, 17 / 19, 2 / 19),
    "a095_010": (1.0, 0.95, 0.10),
    "a080_030": (1.0, 0.80, 0.30),
    "a060_045": (1.0, 0.60, 0.45),
    "out050_005": (1.0, 0.50, 0.05),   # outside condition (i): the per-input bound holds for any D
    "a098_002": (1.0, 0.98, 0.02),
}
KS = [3, 4, 5, 6, 8]


def ratio_of_x(x, K, s, theta=0.5):
    """theta > 1/2 only used as a continuation surrogate (bad set r_i <= theta is larger)."""
    v = frame_from_x(x, K, s)
    p, q, P = frame_stats(v)
    qq = 2 * theta * (p + q) - p      # r_i <= theta  <=>  qq_i - n.P_i >= 0 (qq = q at theta=1/2)
    return mu_H_gl(qq, P) / (s[2] / s[0])


def x_from_isometry(Q0):
    K = Q0.shape[0]
    return np.concatenate([Q0.real.ravel(), Q0.imag.ravel()])


def E_seed(K, rng):
    """isometry whose frame is E with the third (and further) outcomes split."""
    a = np.array([[1 / np.sqrt(2), 0, 1 / np.sqrt(2)],
                  [1 / np.sqrt(2), 0, -1 / np.sqrt(2)],
                  [0, 1, 0]], dtype=complex)
    rows = [a[0], a[1], a[2]]
    while len(rows) < K:
        j = rng.integers(len(rows))
        t = rng.uniform(0.2, 0.8)
        r = rows.pop(j)
        rows += [np.sqrt(t) * r, np.sqrt(1 - t) * r]
    Q0 = np.conj(np.array(rows))      # frame = conj(Q) * sqrt(s)
    return x_from_isometry(Q0)


def run_one(tag, s, K, seed, budget):
    rng = np.random.default_rng(seed)
    s = np.array(s, float)
    f = lambda x: -ratio_of_x(x, K, s)
    best = (np.inf, None, None)
    runs = []
    starts = [("rand", rng.normal(size=6 * K)) for _ in range(budget["n_rand"])]
    starts += [("Eseed%.3g" % nz, E_seed(K, rng) + nz * rng.normal(size=6 * K))
               for nz in budget["seed_noises"]]
    for kind, x0 in starts:
        if kind == "rand":
            # continuation in the threshold: 0.62 -> 0.56 -> 0.52 -> 0.5 (final, the real objective)
            for th in (0.62, 0.56, 0.52):
                g = lambda x, th=th: -ratio_of_x(x, K, s, th)
                x0 = optimize.minimize(g, x0, method="Nelder-Mead",
                                       options={"maxfev": budget["maxfev"] // 3, "adaptive": True}).x
        r = optimize.minimize(f, x0, method="Nelder-Mead",
                              options={"maxfev": budget["maxfev"], "xatol": 1e-10, "fatol": 1e-13,
                                       "adaptive": True})
        runs.append({"kind": kind, "ratio": float(-r.fun), "nfev": int(r.nfev)})
        if r.fun < best[0]:
            best = (r.fun, r.x, kind)
    if K <= 4:
        r = optimize.differential_evolution(f, [(-1.5, 1.5)] * (6 * K), seed=int(seed % 2**31),
                                            popsize=budget["de_pop"], maxiter=budget["de_iter"],
                                            tol=1e-12, polish=False)
        r2 = optimize.minimize(f, r.x, method="Nelder-Mead",
                               options={"maxfev": budget["maxfev"], "adaptive": True})
        runs.append({"kind": "DE+NM", "ratio": float(-r2.fun), "ratio_DE": float(-r.fun)})
        if r2.fun < best[0]:
            best = (r2.fun, r2.x, "DE+NM")
    v = frame_from_x(best[1], K, s)
    p, q, P = frame_stats(v)
    mq, eq = mu_H_quad(q, P)
    mc = mu_H_mc(q, P, 1_000_000, np.random.default_rng(seed + 1))
    c = s[2] / s[0]
    return {"tag": tag, "s": s.tolist(), "K": K, "seed": seed, "runs": runs,
            "best_kind": best[2], "best_ratio_gl": float(-best[0]),
            "best_ratio_quad": float(mq / c), "quad_err_ratio": float(eq / c),
            "best_ratio_mc": float(mc / c), "mc_se_ratio": float(np.sqrt(max(mc * (1 - mc), 1e-12) / 1e6) / c),
            "best_frame_p": p.tolist(), "best_frame_q": q.tolist(), "best_frame_P": P.tolist()}


def worker(args):
    tag, s, budget, base_seed = args
    out = []
    path = os.path.join(HERE, "results", "adv_search_%s.json" % tag)
    t0 = time.time()
    for K in KS:
        res = run_one(tag, s, K, base_seed + 1000 * K, budget)
        res["seconds_cum"] = time.time() - t0
        out.append(res)
        with open(path, "w") as fh:
            json.dump(out, fh, indent=1)
        print("%s K=%d best gl %.12f quad %.12f (+-%.1e) mc %.4f+-%.4f kind %s t=%.0fs" %
              (tag, K, res["best_ratio_gl"], res["best_ratio_quad"], res["quad_err_ratio"],
               res["best_ratio_mc"], res["mc_se_ratio"], res["best_kind"], res["seconds_cum"]), flush=True)
    return out


if __name__ == "__main__":
    import multiprocessing as mp
    budget = {"n_rand": 3, "seed_noises": [0.0, 0.003, 0.01, 0.03], "maxfev": 3000, "de_pop": 8, "de_iter": 40}
    tasks = [(tag, s, budget, 777_000 + 31 * i) for i, (tag, s) in enumerate(SPECTRA.items())]
    ctx = mp.get_context("spawn")
    with ctx.Pool(2) as pool:
        allres = pool.map(worker, tasks, chunksize=1)
    summary = []
    for lst in allres:
        for r in lst:
            summary.append({k: r[k] for k in ("tag", "s", "K", "best_kind", "best_ratio_gl", "best_ratio_quad",
                                              "quad_err_ratio", "best_ratio_mc", "mc_se_ratio")})
    with open(os.path.join(HERE, "results", "adv_search_summary.json"), "w") as fh:
        json.dump({"budget": budget, "spectra": SPECTRA, "Ks": KS, "rows": summary,
                   "max_ratio_quad": max(r["best_ratio_quad"] for r in summary),
                   "max_ratio_gl": max(r["best_ratio_gl"] for r in summary)}, fh, indent=1)
    print("DONE max ratio quad", max(r["best_ratio_quad"] for r in summary))
