"""Second adversarial round for claim K2: larger K, stronger threshold continuation from random
starts (0.75 -> 0.65 -> 0.58 -> 0.53 -> 0.5), extra spectra (near-rank-2 corner, near the (i) edge),
plus SU(2)-rotated copies of E at s1 = s2 (the only D-preserving rotations that tilt the zone).
Checkpoint after every (spectrum, K) in results/adv3_<tag>.json.  Numerical.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
import sys, json, time
import numpy as np
from scipy import optimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import frame_from_x, frame_stats, mu_H_gl, mu_H_quad, E_frame  # noqa
from adv_search import ratio_of_x  # noqa

SPECTRA = {"c099_001": (1.0, 0.99, 0.01), "v5x8": (1.0, 17 / 19, 2 / 19),
           "ss_010": (1.0, 1.0, 0.10), "a085_020": (1.0, 0.85, 0.20)}
KS = [5, 6, 8, 10]
THS = (0.95, 0.85, 0.75, 0.65, 0.58, 0.53)


def run(tag, s, K, seed, n_rand, maxfev):
    rng = np.random.default_rng(seed)
    s = np.array(s, float)
    best = (-1.0, None)
    runs = []
    for _ in range(n_rand):
        x = rng.normal(size=6 * K)
        for th in THS:
            g = lambda y, th=th: -ratio_of_x(y, K, s, th)
            x = optimize.minimize(g, x, method="Nelder-Mead", options={"maxfev": maxfev // 3, "adaptive": True}).x
        r = optimize.minimize(lambda y: -ratio_of_x(y, K, s), x, method="Nelder-Mead",
                              options={"maxfev": maxfev, "adaptive": True, "xatol": 1e-10, "fatol": 1e-13})
        runs.append(float(-r.fun))
        if -r.fun > best[0]:
            best = (float(-r.fun), r.x)
    v = frame_from_x(best[1], K, s)
    p, q, P = frame_stats(v)
    mq, eq = mu_H_quad(q, P)
    c = s[2] / s[0]
    return {"tag": tag, "s": s.tolist(), "K": K, "runs": runs, "best_ratio_gl": best[0],
            "best_ratio_quad": mq / c, "quad_err_ratio": eq / c}


def worker(args):
    tag, s, seed = args
    out = []
    t0 = time.time()
    for K in KS:
        res = run(tag, s, K, seed + 97 * K, n_rand=4, maxfev=1500)
        res["seconds_cum"] = time.time() - t0
        out.append(res)
        json.dump(out, open(os.path.join(HERE, "results", "adv3_%s.json" % tag), "w"), indent=1)
        print("%s K=%d best quad %.15f runs %s t=%.0f" % (tag, K, res["best_ratio_quad"],
              [round(x, 4) for x in res["runs"]], res["seconds_cum"]), flush=True)
    return out


def rotated_E():
    """s1 = s2: frames (U+1) E, U in U(2) random; bad set = tilted half band, measure <= s3/s1."""
    rng = np.random.default_rng(424242)
    rows = []
    for c in (0.05, 0.2, 0.5):
        s = np.array([1.0, 1.0, c])
        mx = 0.0
        for _ in range(200):
            Z = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
            U, _ = np.linalg.qr(Z)
            Ufull = np.eye(3, dtype=complex); Ufull[:2, :2] = U
            v = (Ufull @ E_frame(s).T).T
            assert np.abs(sum(np.outer(a, a.conj()) for a in v) - np.diag(s)).max() < 1e-12
            p, q, P = frame_stats(v)
            mx = max(mx, mu_H_gl(q, P) / c)
        rows.append({"s3_over_s1": c, "max_ratio_over_200_rotations": mx})
        print("rotated E", c, mx, flush=True)
    return rows


if __name__ == "__main__":
    import multiprocessing as mp
    tasks = [(tag, s, 616_000 + 17 * i) for i, (tag, s) in enumerate(SPECTRA.items())]
    with mp.get_context("spawn").Pool(2) as pool:
        allres = pool.map(worker, tasks, chunksize=1)
    rot = None
    rows = [{k: r[k] for k in ("tag", "s", "K", "best_ratio_gl", "best_ratio_quad", "quad_err_ratio")}
            for lst in allres for r in lst]
    json.dump({"rows": rows, "rotated_E": rot, "max_ratio_quad": max(r["best_ratio_quad"] for r in rows)},
              open(os.path.join(HERE, "results", "adv3_summary.json"), "w"), indent=1)
    print("DONE max", max(r["best_ratio_quad"] for r in rows))
