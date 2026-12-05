"""Reproduce the verified E = 18421099/400000000 (= 0.0460527475) 199/200 certificate from archived seeds.

Run from hh30-search/ using the search .venv:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \\
      .venv/bin/python search/reproduce_0460527475.py runs/repro-0460527475

Requires unpacked archive-seeds.tar.gz, warm-04605275.tar.gz, compiled search/map.so and
search/fixed96.so / search/fixed_cross.so, and official check.py linked at hh30-search/check.py.

On the toolchain used for the submission (Apple Silicon, Python 3.13.11, NumPy 2.3.5, SciPy 1.17.1,
mpmath 1.3.0, Boost 1.88.0 cpp_bin_float_quad map.so) every stage is deterministic and the output is
byte-identical to submission/certificate.json; each intermediate equals the archived production files
(stages 1-2: runs/0.0460527475-d2, stages 3-4: runs/0.0460527475-d2-ex, stages 5-7:
runs/0.0460527475-exact33-w12-e2). The script exits 0 only on that byte-for-byte match.
"""
import argparse
import hashlib
import json
import pickle
import sys
import warnings
from pathlib import Path
import numpy as np
from scipy.optimize import OptimizeWarning, minimize, linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
import affine_passage_exact
from build_deg3 import build_geometry, smooth_shapes, strict_deg
from build_budget import transfer
from transport_cost import Prices
from smooth_faces import Smooth
from scatter import geom, endpoints
from allocate_ends import Motion
from physical_passages import parts, transplant
from audit import read_cert
from qmap import QMap, coordinates
from meshjoin import build, overlaps
from boxes import save
from quickmesh import test as quickmesh_test

SUBMISSION_SHA256 = '00d016e2f61306ae7e705a5115a2d883e1c220db3a8244190cae824df05ceb78'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out_dir')
    ap.add_argument('--workers', type=int, default=12)
    args = ap.parse_args()
    warnings.filterwarnings('ignore', category=OptimizeWarning)

    out = Path(args.out_dir)
    out.mkdir(parents=True, exist_ok=True)
    estr = '0.0460527475'
    settings = (96, 24, 2, '3/11')

    # Stage 1: Continue saddles & heteroclinic arcs and optimize the 4 phases against the *measured* strict
    # 96/24/2 interval-loss costs of the E = 0.04605275 warm start. These four numbers are the "measured cost"
    # line of runs/0.04605275/budget.log (written by `continue_search.py 0.04605275 budget`). After the 96/24/2
    # wrapping excess they leave Arc 0 with ~+0.0037% relative slack over Arc 1.
    # Do NOT substitute build_deg3's default modeled weights [0.00321251, 0.00277858, 0.00731625, 0.01455056]:
    # those were tuned for the tm_degree=3 trials, give different phases, and lead to a different candidate that
    # passes the corner screen but fails the full 1,200-task check (N141 -> N142 edge B exceeds the work budget).
    measured_weights = [0.00321586, 0.00278215, 0.00732662, 0.01456128]
    ch, d = build_geometry(estr, out, 'runs/0.04605275/geometry-datum.pkl', measured_weights)

    # Stage 2: Initial face smoothing from warm-start 0.04605275 shapes (radius=32, target_sec=2e-7)
    pre = smooth_shapes(ch, d, 'runs/0.04605275/geometry-ch.pkl', 'runs/0.04605275/smooth.pkl', out)

    # Stage 3: Excess-aware face smoothing against cap_eff = (hi - lo) - excess_96_24_2
    excess = np.array([[3.01e-6, 3.28e-6], [9.96e-6, 9.98e-6]])
    lam, K, A, ph, _ = geom(d)
    lo, hi, *_ = endpoints(lam, K, A, ph, np.array([101, 98]), 0)
    cap_eff = (hi - lo) - excess
    for j in [0, 1]:
        C = Prices(ch, d, pre, j, 32, 256)
        v = C.base[C.ids].ravel().copy()
        ss = Smooth(C, cap_eff[j], 2e-7)
        for _ in range(4):
            C.adjust(v); dd, gg = ss.vals(v); tot = dd.sum(axis=0)
            _, J = ss.jac(v); active = np.max(abs(J), axis=1) > 1e-9
            tgt = np.full(len(gg), 2e-7); tgt[12 * ss.e:] = 0.001
            keep = active; x0 = np.r_[v, tot.max() + 1e-6]
            def con(x): h, gv = ss.vals(x[:-1]); return np.r_[gv[keep] - tgt[keep], x[-1] - h.sum(axis=0)]
            def cj(x): h, jv = ss.jac(x[:-1]); A_m = np.vstack((jv[keep], -h)); return np.column_stack((A_m, np.r_[np.zeros(keep.sum()), 1., 1.]))
            bd = [(max(2e-6, w - .22), min(np.pi - 2e-6, w + .22)) for w in v] + [(0., 10.)]
            jac = np.r_[np.zeros(len(v)), 1.]
            res = minimize(lambda x: x[-1], x0, jac=lambda x: jac, method='SLSQP',
                           constraints=[dict(type='ineq', fun=con, jac=cj)], bounds=bd,
                           options={'ftol': 2e-11, 'maxiter': 120})
            v1 = res.x[:-1]; C.adjust(v1); hh, gg = ss.vals(v1)
            if not np.isfinite(v1).all() or gg.min() < -0.005 or hh.sum(axis=0).max() > 1.02 * tot.max():
                break
            v = v1
            if res.nit < 6:
                break
        C.assign(v, pre, j)
    pickle.dump(pre, open(out / 'smooth-ex.pkl', 'wb'))

    # Stage 4: Strict 96/24/2 interval-loss measurement and tight displacement allocation
    pre2, ratio = strict_deg(ch, d, pre, settings, args.workers, out / 'loss-96-24-2.pkl',
                             gain=1.00001, alloc=0.0, redist=0.99999)
    pickle.dump(pre2, open(out / 'strict-pre.pkl', 'wb'))
    assert np.min(ratio) > 1.0, f'Infeasible budget ratio: {ratio}'

    # Stage 5: Macro saddle balance (weight=12.0 favoring branching Saddle 0)
    M = Motion(ch, d, pre2)
    P = QMap(ch['E']); ar = parts(pre2)
    deltas = [parts(M.apply(v.reshape(2, 2) * 1e-5)) for v in np.eye(4)]
    rows = [[], []]; rhs = [[], []]; sgn = np.array([1, -1])
    for j, (ia, ib) in enumerate([(13, 15), (15, 13)]):
        h = 1 - j
        k = [101, 98][j] - (pre2[2][h][1] - ib - len(ch['refs'][h]) // 2 + len(ch['refs'][j]) // 2 - pre2[2][j][0] - ia)
        for back in [0, 1]:
            src_i = (h, -ib - 1) if not back else (j, ia)
            tar_i = (j, ia) if not back else (h, -ib - 1)
            q = ar[src_i[0]][src_i[1]]; z = ar[tar_i[0]][tar_i[1]]
            ss_d = [v[src_i[0]][src_i[1]] for v in deltas]; tt_d = [v[tar_i[0]][tar_i[1]] for v in deltas]
            for m in ([k, k + 1] if not j else [k]):
                for side in [-1., 1.]:
                    for t in [-1., 0., 1.]:
                        a, b = (side, t) if not back else (t, side)
                        p = q['c'] + a * q['u'] + b * q['s']
                        if back: y, J = P(p * sgn, True, halves=2 * m); y = y * sgn; J = sgn[:, None] * J * sgn
                        else: y, J = P(p, True, halves=2 * m)
                        ab = coordinates(y - z['c'], z['u'], z['s']); sg = np.sign(float(ab[back]))
                        deriv = []
                        for u, v in zip(ss_d, tt_d):
                            dv = (u['c'] - q['c']) + a * (u['u'] - q['u']) + b * (u['s'] - q['s'])
                            dy = (v['c'] - z['c']) + ab[0] * (v['u'] - z['u']) + ab[1] * (v['s'] - z['s'])
                            deriv.append(float(coordinates(J @ dv - dy, z['u'], z['s'])[back]) * sg)
                        rows[j].append(deriv); rhs[j].append(float(sg * ab[back] - 1))
    weight = 12.0
    A_lp = np.vstack([rows[0], np.array(rows[1]) * weight]); b_lp = np.r_[rhs[0], np.array(rhs[1]) * weight]
    o = linprog(np.r_[np.zeros(4), -1], A_ub=np.column_stack([-A_lp, np.ones(len(b_lp))]), b_ub=b_lp,
                bounds=[(-15, 15)] * 4 + [(-.1, .05)], method='highs',
                options={'threads': 1, 'primal_feasibility_tolerance': 1e-10})
    assert o.success

    # Stage 6: 33-point exact-residual 113-bit QMap SLP saddle fitting (extra=2)
    old = pickle.load(open('trials/c0529-ch.pkl', 'rb'))
    cert = read_cert('trials/ready0529')
    pt = M.apply((o.x[:4] * 1e-5).reshape(2, 2))
    ans0 = affine_passage_exact.fitarm(ch, pt, 0, [transplant(old, ch, parts(pt), cert, 0, 13, 16)], 2, 1e-10, outer_weight=0.35)
    assert ans0 is not None
    pt1, arm0 = ans0
    ans1 = affine_passage_exact.fitarm(ch, pt1, 1, [transplant(old, ch, parts(pt1), cert, 1, 11, 15)], 2, 1e-10, outer_weight=0.35)
    assert ans1 is not None
    pt2, arm1 = ans1

    # Stage 7: Assemble 200-box chain, export JSON, and run deepest-corner subdivision screen
    z, es = build(ch, parts(pt2), [arm0, arm1])
    assert len(z) == 200 and not overlaps(z)
    raw_dir = str(out / 'candidate-raw'); cand_dir = str(out / 'candidate')
    save(raw_dir, ch, z, es, np.ones(len(z)), np.ones(len(z)), *settings)
    p_raw = Path(raw_dir, 'certificate.json'); doc = json.loads(p_raw.read_text())
    for i_e, j_e in es:
        if i_e > j_e + 30:
            doc['hsets'][i_e]['segments'] = [arm0, arm1][int(j_e != 0)]['segments']
    p_raw.write_text(json.dumps(doc, indent=1) + '\n')
    ok = quickmesh_test(raw_dir, cand_dir, 'trials/mfix5276')
    assert ok, 'quickmesh corner screen failed'

    # Stage 8: Compare with the stock-verified submission. The corner screen above is only a preflight; a
    # candidate that is not byte-identical to the submission has no verdict until it passes the full native
    # screen and the unmodified stock checker.
    cand = Path(cand_dir, 'certificate.json')
    digest = hashlib.sha256(cand.read_bytes()).hexdigest()
    print('Wrote corner-screened candidate to', cand)
    print('SHA-256', digest)
    if digest == SUBMISSION_SHA256:
        print('MATCH: byte-identical to the stock-verified submission/certificate.json')
        return 0
    print('MISMATCH: expected', SUBMISSION_SHA256)
    print('This candidate is UNVERIFIED. The search uses 113-bit floats and LP/SLSQP solvers, so another '
          'platform or NumPy/SciPy/mpmath version can change the last digits. Run the full native screen and '
          'the stock checker on it before relying on it.')
    return 1


if __name__ == '__main__':
    sys.exit(main())
