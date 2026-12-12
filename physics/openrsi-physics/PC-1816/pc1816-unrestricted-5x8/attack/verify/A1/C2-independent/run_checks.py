"""Numerical stress tests for condition (ii) (C2), independent of the track's scripts.

Parts (run e.g. `python run_checks.py A B C D E`):
  A  hemisphere marginals n_z and |n.h| ~ U[0,1] by semi-analytic quadrature
     (and a Gaussian-normalised Monte Carlo that does not use Archimedes)
  B  semi-analytic bad-set measure vs direct C^3 Monte Carlo (validates the Bloch
     reduction p n.h > q  <=>  overlap^2 > 1/2 and the quadrature)
  C  random frames: max of b / (2 s3/s1)
  D  adversarial Nelder-Mead maximisation of b / (2 s3/s1) over frames (2 processes)
  E  end-to-end multi-input instances with s1 > 2 m s3: common ray, selection,
     cross-party nonorthogonality, explicit C^9 Born probabilities
Results are checkpointed to results/numeric_<part>.json.
"""
import json
import os
import sys
import time
import multiprocessing as mp
import numpy as np
from scipy.optimize import minimize

import badset as bs

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")


def dump(name, obj):
    with open(os.path.join(RES, "numeric_%s.json" % name), "w") as f:
        json.dump(obj, f, indent=1)


def spectrum(family, rng):
    if family == "rand":
        x = np.sort(rng.uniform(0.01, 1, 3))[::-1]
    elif family == "near_rank2":
        s2 = rng.uniform(0.3, 1)
        x = np.array([1.0, s2, min(s2, 10 ** rng.uniform(-3, -1))])
    elif family == "deg12":
        x = np.array([1.0, 1.0, 10 ** rng.uniform(-3, -0.3)])
    elif family == "unbalanced":
        s2 = 10 ** rng.uniform(-2, 0)
        x = np.array([1.0, s2, s2 * 10 ** rng.uniform(-2, 0)])
    else:
        raise ValueError(family)
    return x / np.linalg.norm(x)


# ------------------------------------------------------------------ part A
def part_A():
    out = {}
    ts = np.linspace(0, 1, 21)
    z = np.array([[0, 0, 1.0]])
    out["nz_cdf_maxdev"] = {}
    for nphi in (512, 8192):
        out["nz_cdf_maxdev"][nphi] = max(abs(bs.semi_analytic_region(z, [t], nphi) - t) for t in ts)
    rng = np.random.default_rng(777001)
    hs = rng.normal(size=(40, 3))
    hs /= np.linalg.norm(hs, axis=1)[:, None]
    hs = np.vstack([hs, [[1, 0, 0]], [[0, 0, 1]], [[0.6, 0, 0.8]]])
    for nphi in (2048, 16384):
        dev = 0.0
        for h in hs:
            for t in ts:
                dev = max(dev, abs(bs.semi_analytic_region(np.array([h, -h]), [t, t], nphi) - t))
        out["abs_nh_cdf_maxdev_43h_nphi%d" % nphi] = dev
    # Monte Carlo with Gaussian-normalised points (independent of Archimedes)
    pts = bs.hemisphere_points(2_000_000, np.random.default_rng(777002))
    mc = 0.0
    for h in hs[:10]:
        x = np.abs(pts @ h)
        for t in ts:
            mc = max(mc, abs(np.mean(x <= t) - t))
    out["abs_nh_cdf_maxdev_MC_2e6_10h"] = mc
    out["MC_std_err_at_t=0.5"] = float(np.sqrt(0.25 / 2e6))
    out["nz_cdf_maxdev_MC_2e6"] = max(abs(np.mean(pts[:, 2] <= t) - t) for t in ts)
    dump("A", out)
    return out


# ------------------------------------------------------------------ part B
def part_B():
    rng = np.random.default_rng(778001)
    pts = bs.hemisphere_points(400_000, np.random.default_rng(778002))
    rays = bs.qubit_rays(pts)
    rows = []
    worst = 0.0
    mismatch_total = 0
    for trial in range(30):
        fam = ["rand", "near_rank2", "deg12", "unbalanced"][trial % 4]
        s = spectrum(fam, rng)
        k = int(rng.integers(3, 9))
        A = bs.random_povm(k, rng)
        V = bs.filtered_frame(A, s)
        frame_err = float(np.max(np.abs(V.T @ V.conj() - np.diag(s))))
        p, q, h, P = bs.frame_data(V)
        mom_err = float(max(abs(p.sum() - s[0] - s[1]), abs(q.sum() - s[2]),
                            np.max(np.abs(P.sum(axis=0) - np.array([0, 0, s[0] - s[1]])))))
        b_sa = bs.semi_analytic_bad(p, q, h, 8192)
        Mdirect = bs.majority_matrix(V, rays)
        b_mc = float(np.mean(~np.any(Mdirect, axis=1)))
        # Bloch-reduced test on the same points, excluding a thin boundary layer
        g = pts @ h.T - (q / p)[None, :]
        Mred = g > 0
        safe = np.all(np.abs(g) > 1e-9, axis=1)
        mism = int(np.sum((Mred != Mdirect)[safe]))
        mismatch_total += mism
        se = float(np.sqrt(max(b_mc * (1 - b_mc), 1e-12) / len(pts)))
        worst = max(worst, abs(b_sa - b_mc) / max(se, 1e-6))
        rows.append(dict(family=fam, k=k, s=s.tolist(), frame_err=frame_err, moment_err=mom_err,
                         b_semi_analytic=b_sa, b_mc_direct=b_mc, mc_se=se, reduction_mismatches=mism,
                         bound_2r_over_s1=float(2 * s[2] / s[0])))
    out = dict(rows=rows, max_abs_diff_in_mc_se_units=worst, reduction_mismatches_total=mismatch_total,
               max_frame_err=max(r["frame_err"] for r in rows), max_moment_err=max(r["moment_err"] for r in rows))
    dump("B", out)
    return out


# ------------------------------------------------------------------ part C
def part_C(ntrials=3000):
    rng = np.random.default_rng(779001)
    best = dict(ratio=-1)
    per_fam = {}
    viol = 0
    for trial in range(ntrials):
        fam = ["rand", "near_rank2", "deg12", "unbalanced"][trial % 4]
        s = spectrum(fam, rng)
        k = int(rng.integers(3, 11))
        A = bs.random_povm(k, rng)
        V = bs.filtered_frame(A, s)
        p, q, h, _ = bs.frame_data(V)
        b = bs.semi_analytic_bad(p, q, h, 1024)
        ratio = b / (2 * s[2] / s[0])
        per_fam[fam] = max(per_fam.get(fam, -1), ratio)
        if ratio > 1:
            viol += 1
        if ratio > best["ratio"]:
            best = dict(ratio=float(ratio), b=b, s=s.tolist(), k=k, family=fam)
    out = dict(ntrials=ntrials, nphi=1024, max_ratio_b_over_2r_over_s1=best, per_family_max=per_fam,
               violations=viol)
    dump("C", out)
    return out


# ------------------------------------------------------------------ part D
def _params_to_frame(x, k, s):
    M = (x[:3 * k] + 1j * x[3 * k:]).reshape(3, k)
    A = bs.isometrize(M)
    return bs.filtered_frame(A, s)


def _neg_ratio(x, k, s, nphi):
    try:
        V = _params_to_frame(x, k, s)
    except Exception:
        return 0.0
    if not np.all(np.isfinite(V)):
        return 0.0
    p, q, h, _ = bs.frame_data(V)
    b = bs.semi_analytic_bad(p, q, h, nphi)
    return -b / (2 * s[2] / s[0])


def _frame_to_params(V, s, k, rng, noise):
    A = bs.frame_to_povm(V, s)            # 3 x k0
    k0 = A.shape[1]
    if k0 < k:   # split outcomes: alpha -> alpha/sqrt(2) twice keeps sum alpha alpha^dag
        cols = [A[:, i] for i in range(k0)]
        while len(cols) < k:
            c = cols.pop(0)
            cols += [c / np.sqrt(2), c / np.sqrt(2)]
        A = np.stack(cols, axis=1)
    M = A + noise * (rng.normal(size=A.shape) + 1j * rng.normal(size=A.shape))
    return np.concatenate([M.real.ravel(), M.imag.ravel()])


def _job(args):
    jid, s, k, start, seed = args
    rng = np.random.default_rng(seed)
    s = np.asarray(s, float)
    if start == "random":
        x0 = rng.normal(size=6 * k)
    elif start == "extremal_z":
        x0 = _frame_to_params(bs.extremal_z_frame(s), s, k, rng, 0.05)
    else:
        raise ValueError(start)
    t0 = time.time()
    best_x, best_f = x0, _neg_ratio(x0, k, s, 256)
    x = x0
    for rnd in range(3):
        r = minimize(_neg_ratio, x, args=(k, s, 256), method="Nelder-Mead",
                     options=dict(maxiter=4000, maxfev=4000, xatol=1e-7, fatol=1e-9, adaptive=True))
        if r.fun < best_f:
            best_x, best_f = r.x, r.fun
        x = best_x + 0.02 * rng.normal(size=best_x.shape)
    fine = -_neg_ratio(best_x, k, s, 8192)
    V = _params_to_frame(best_x, k, s)
    pts = bs.hemisphere_points(400_000, np.random.default_rng(seed + 1))
    b_mc = bs.mc_bad(V, bs.qubit_rays(pts))
    return dict(job=jid, s=s.tolist(), k=k, start=start, seed=seed, ratio_nphi256=float(-best_f),
                ratio_nphi8192=float(fine), ratio_mc_direct=float(b_mc / (2 * s[2] / s[0])),
                mc_se_ratio=float(np.sqrt(max(b_mc * (1 - b_mc), 1e-12) / 4e5) / (2 * s[2] / s[0])),
                seconds=time.time() - t0)


def part_D(nproc=2):
    spectra = {"deg12_r0.05": [1, 1, 0.05], "r0.05_s2=0.5": [1, 0.5, 0.05], "r0.05_s2=0.06": [1, 0.06, 0.05],
               "deg12_r0.01": [1, 1, 0.01], "r0.2_s2=0.9": [1, 0.9, 0.2], "r0.03_s2=0.7": [1, 0.7, 0.03]}
    jobs = []
    jid = 0
    for name, s in spectra.items():
        for k in (3, 4, 6, 8):
            for start, nrep in (("random", 2), ("extremal_z", 1)):
                for rep in range(nrep):
                    jobs.append((jid, s, k, start, 990000 + 17 * jid))
                    jid += 1
    rows = []
    with mp.get_context("spawn").Pool(nproc) as pool:
        for r in pool.imap_unordered(_job, jobs):
            rows.append(r)
            print("D job %3d k=%d %-10s s=%s ratio256=%.4f ratio8192=%.4f mc=%.4f (%.0fs)" % (
                r["job"], r["k"], r["start"], r["s"], r["ratio_nphi256"], r["ratio_nphi8192"],
                r["ratio_mc_direct"], r["seconds"]), flush=True)
            dump("D", dict(partial=True, rows=rows))
    out = dict(partial=False, njobs=len(jobs), rows=sorted(rows, key=lambda r: r["job"]),
               max_ratio_nphi8192=max(r["ratio_nphi8192"] for r in rows),
               max_ratio_mc=max(r["ratio_mc_direct"] for r in rows),
               note="ratio = b / (2 s3/s1); the theorem asserts ratio <= 1 for every frame")
    dump("D", out)
    return out


# ------------------------------------------------------------------ part E
def rotate_top(V, rng, s):
    """Symmetries of D: SU(2) on the (e1,e2) block if s1 == s2, else diagonal phases."""
    if abs(s[0] - s[1]) < 1e-15:
        X = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        U, _ = np.linalg.qr(X)
    else:
        U = np.diag(np.exp(1j * rng.uniform(0, 2 * np.pi, 2)))
    W = V.copy()
    W[:, :2] = V[:, :2] @ U.T
    W[:, 2] *= np.exp(1j * rng.uniform(0, 2 * np.pi))
    return W


def part_E():
    rng = np.random.default_rng(780001)
    pts = bs.hemisphere_points(300_000, np.random.default_rng(780002))
    rays = bs.qubit_rays(pts)
    cases = []
    for case in range(60):
        nx, ny = [(5, 8), (6, 7), (4, 11)][case % 3]
        m = nx + ny
        fam = ["deg12", "near_rank2", "rand_ratio"][(case // 3) % 3]
        ratio = 1.0 / (2 * m) * rng.uniform(0.6, 0.99)      # s3/s1 < 1/(2m): theorem says classical wins
        if fam == "deg12":
            s = np.array([1.0, 1.0, ratio])
        elif fam == "near_rank2":
            s = np.array([1.0, rng.uniform(max(ratio, 0.3), 1.0), ratio])
        else:
            s = np.array([1.0, rng.uniform(ratio, 1.0), ratio])
        s = s / np.linalg.norm(s)
        frames = []
        kinds = []
        for j in range(m):
            u = rng.uniform()
            if u < 0.4:
                V = rotate_top(bs.extremal_z_frame(s), rng, s)
                kinds.append("extremal_rot")
            else:
                V = bs.filtered_frame(bs.random_povm(int(rng.integers(3, 9)), rng), s)
                kinds.append("random")
            frames.append(V)
        good_all = np.ones(len(pts), bool)
        bad_meas = []
        margins = np.full(len(pts), np.inf)
        for V in frames:
            c = rays
            ov = np.abs(np.conj(c[:, 0])[:, None] * V[None, :, 0] + np.conj(c[:, 1])[:, None] * V[None, :, 1]) ** 2
            nrm = np.sum(np.abs(V) ** 2, axis=1)
            score = np.max(2 * ov / nrm[None, :] - 1, axis=1)
            good_all &= score > 0
            margins = np.minimum(margins, score)
            bad_meas.append(float(np.mean(score <= 0)))
        rec = dict(case=case, shape=[nx, ny], s=s.tolist(), s3_over_s1=float(s[2] / s[0]), kinds=kinds,
                   sum_bad_mc=float(np.sum(bad_meas)), union_bound=float(m * 2 * s[2] / s[0]),
                   frac_common_good=float(np.mean(good_all)))
        if not np.any(good_all):
            rec["success"] = False
            cases.append(rec)
            continue
        idx = int(np.argmax(np.where(good_all, margins, -np.inf)))
        c = rays[idx]
        e = np.array([c[0], c[1], 0])
        sel = []
        for V in frames:
            nrm = np.sum(np.abs(V) ** 2, axis=1)
            ovn = np.abs(V @ e.conj()) ** 2 / nrm
            i = int(np.argmax(ovn))
            sel.append((i, float(ovn[i])))
        # cross-party nonorthogonality and explicit Born probabilities in C^9
        psi = np.zeros(9, complex)
        for i in range(3):
            psi[3 * i + i] = s[i]
        min_norm_inner = np.inf
        min_born = np.inf
        born_err = 0.0
        lemma_ok = True
        for x in range(nx):
            uA = frames[x][sel[x][0]]
            alpha = np.conj(uA / np.sqrt(s))
            for y in range(ny):
                uB = frames[nx + y][sel[nx + y][0]]
                beta = uB / np.sqrt(s)
                inner = np.vdot(uB, uA)
                born = abs(np.vdot(np.kron(alpha, beta), psi)) ** 2
                born_err = max(born_err, abs(born - abs(inner) ** 2))
                ni = abs(inner) / (np.linalg.norm(uA) * np.linalg.norm(uB))
                cA, cB = sel[x][1], sel[nx + y][1]
                lb = np.sqrt(cA * cB) - np.sqrt((1 - cA) * (1 - cB))
                lemma_ok &= bool(ni >= lb - 1e-12)
                min_norm_inner = min(min_norm_inner, ni)
                min_born = min(min_born, born)
        rec.update(success=bool(min_norm_inner > 0 and min_born > 0), min_normalized_inner=float(min_norm_inner),
                   min_born_prob=float(min_born), born_vs_filtered_err=float(born_err), two_vector_lemma_ok=lemma_ok,
                   min_selected_overlap=float(min(o for _, o in sel)))
        cases.append(rec)
    out = dict(cases=cases, all_success=all(c.get("success") for c in cases),
               max_sum_bad=max(c["sum_bad_mc"] for c in cases),
               max_union_bound=max(c["union_bound"] for c in cases),
               min_normalized_inner=min(c.get("min_normalized_inner", 0) for c in cases),
               min_born=min(c.get("min_born_prob", 0) for c in cases),
               max_born_err=max(c.get("born_vs_filtered_err", 0) for c in cases),
               lemma_ok=all(c.get("two_vector_lemma_ok", False) for c in cases))
    dump("E", out)
    return out


if __name__ == "__main__":
    parts = sys.argv[1:] or ["A", "B", "C", "D", "E"]
    for prt in parts:
        t0 = time.time()
        out = globals()["part_" + prt]()
        summ = {k: v for k, v in out.items() if k not in ("rows", "cases")}
        print("PART", prt, "(%.1fs)" % (time.time() - t0), json.dumps(summ, default=str)[:1500], flush=True)
