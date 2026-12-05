"""End-to-end builder for tm_degree=3 (e.g., 96/26/3 step=3/11) 199/200 certificates."""
import argparse
import json
import pickle
import warnings
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from scipy.optimize import OptimizeWarning, minimize, linprog

from qmap import QMap, eig, fl, mp, coordinates, cross
from scatter import geom, endpoints
from shoot_phases import getdatum
from diagonal import chords
from build_budget import transfer, segments
from transport_cost import Prices, solve, restore
from smooth_faces import Smooth
from fast_bounds import init
from polish import ranges
from strictcost import hparams
from allocate_ends import Motion
from physical_passages import parts, transplant, seed_model
from affine_passage_5pt import fitarm
from audit import read_cert
from meshjoin import build, overlaps
from boxes import save, number
from chart import chart
from diagonal_data import Inverse


def build_geometry(energy_str, out_dir, orig_datum_path, weights, pws=(2.29, 2.17), cderiv=(0.022, -0.072)):
    pp = mp.mpf(energy_str)
    anchors = ['.0460527', '.0460528', '.0460529', '.046053']
    xs = [mp.mpf(x) for x in anchors]
    w_interp = [mp.fprod((pp - xx) / (x - xx) for xx in xs if xx != x) for x in xs]
    G = [pickle.load(open('trials/geo' + z + '.pkl', 'rb')) for z in anchors]
    def node(ns):
        ans = {}
        for k in ['c', 'u', 's', 'p', 'J', 'q', 'K', 'H', 'G']:
            ww = w_interp if ns[0][k].dtype == object else list(map(float, w_interp))
            ans[k] = sum(b * z[k] for b, z in zip(ww, ns))
        return ans
    g = dict(E=str(pp), fixed=[node(q) for q in zip(*[z['fixed'] for z in G])],
             arcs=[[node(q) for q in zip(*[z['arcs'][j] for z in G])] for j in [0, 1]])
    P = QMap(pp)
    for f in g['fixed']:
        c = P.fixed(f['c']); _, J = P(c, True); lam, u, s = eig(J)
        f['u'] = u * mp.sign(u @ f['u']); f['s'] = s * mp.sign(s @ f['s']); f['c'] = c; f['J'] = J
    old_d = pickle.load(open(orig_datum_path, 'rb'))
    orig_m = geom(old_d)
    orig = orig_m[3]
    low = geom(pickle.load(open('trials/dia0527.pkl', 'rb')))
    hi8 = geom(pickle.load(open('trials/short0528-datum.pkl', 'rb')))
    t_e = float((pp - xs[0]) / (xs[1] - xs[0]))
    lam = low[0] + t_e * (hi8[0] - low[0])
    C = low[1] + t_e * (hi8[1] - low[1])
    amp = np.exp(np.log(low[2]) + t_e * (np.log(hi8[2]) - np.log(low[2])))
    w_arr = np.asarray(weights).reshape(2, 2)
    pw_arr = np.asarray(pws).reshape(2, 1)
    cd_arr = np.asarray(cderiv).reshape(2, 1)
    c0 = orig.mean(axis=1, keepdims=True)
    w0 = (orig[:, 0] - orig[:, 1])[:, None]
    def obj(x):
        ph = x.reshape(2, 2)
        lo, hi, _, _ = endpoints(lam, C, amp, ph, np.array([101, 98]), 0)
        width = (ph[:, 0] - ph[:, 1])[:, None]
        ctr = ph.mean(axis=1, keepdims=True)
        cost = w_arr * (width / w0) ** pw_arr * np.exp(cd_arr * (ctr - c0))
        return -np.min((hi - lo) / cost)
    res = minimize(obj, orig.ravel(), method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-10, 'maxiter': 5000})
    ph = res.x.reshape(2, 2)
    print(f'Optimized phases for E={energy_str}: {ph.ravel()}, predicted min ratio={-res.fun:.6f}', flush=True)
    d = getdatum(g, old_d, ph)
    l, K, A, t_ph, _ = geom(d)
    lo, hi, ds, _ = endpoints(l, K, A, t_ph, np.array([101, 98]), 0)
    coef = (lo + hi) / (2 * ds) + 0.5
    ch = chords(d, -1, (coef[:, 0] - coef[:, 1]) / 2, coef.mean(axis=1))
    print('Action capacity:', hi - lo, flush=True)
    pickle.dump(ch, open(out_dir / 'geometry-ch.pkl', 'wb'))
    pickle.dump(d, open(out_dir / 'geometry-datum.pkl', 'wb'))
    return ch, d


def smooth_shapes(ch, d, src_ch_path, src_shape_path, out_dir, radius=32, target_sec=2e-7, eps_s=2e-7, rounds=5):
    old_ch = pickle.load(open(src_ch_path, 'rb'))
    pre = pickle.load(open(src_shape_path, 'rb'))
    pre = transfer(ch, old_ch, pre)
    lam, K, A, ph, _ = geom(d)
    lo, hi, *_ = endpoints(lam, K, A, ph, np.array([101, 98]), 0)
    cap = hi - lo
    for j in [0, 1]:
        C = Prices(ch, d, pre, j, radius, 256)
        v = C.base[C.ids].ravel().copy()
        ss = Smooth(C, cap[j], eps_s)
        for rr in range(rounds):
            C.adjust(v); dd, gg = ss.vals(v); tot = dd.sum(axis=0)
            _, J = ss.jac(v); active = np.max(abs(J), axis=1) > 1e-9
            tgt = np.full(len(gg), target_sec); tgt[12 * ss.e:] = 0.001
            keep = active
            x0 = np.r_[v, tot.max() + 1e-6]
            def con(x):
                h, gv = ss.vals(x[:-1]); return np.r_[gv[keep] - tgt[keep], x[-1] - h.sum(axis=0)]
            def cj(x):
                h, jv = ss.jac(x[:-1]); A_m = np.vstack((jv[keep], -h))
                return np.column_stack((A_m, np.r_[np.zeros(keep.sum()), 1., 1.]))
            bd = [(max(2e-6, w - .22), min(np.pi - 2e-6, w + .22)) for w in v] + [(0., 10.)]
            jac = np.r_[np.zeros(len(v)), 1.]
            res = minimize(lambda x: x[-1], x0, jac=lambda x: jac, method='SLSQP',
                           constraints=[dict(type='ineq', fun=con, jac=cj)], bounds=bd,
                           options={'ftol': 2e-11, 'maxiter': 120})
            v1 = res.x[:-1]; C.adjust(v1); hh, gg = ss.vals(v1)
            print(f'Arc {j} SLSQP {rr} ({res.nit}): rel={hh.sum(axis=0)} min_g={gg.min():.3e}', flush=True)
            if not np.isfinite(v1).all() or gg.min() < -0.005 or hh.sum(axis=0).max() > 1.02 * tot.max():
                break
            v = v1
            if res.nit < 6:
                break
        C.assign(v, pre, j)
        c = np.maximum(0, C.signed(v)).sum(axis=(0, 2))
        print(f'Arc {j} final modeled cost={c}, avail={cap[j]}, ratio={cap[j]/c}', flush=True)
    pickle.dump(pre, open(out_dir / 'smooth.pkl', 'wb'))
    return pre


def strict_deg(data, datum, pre, settings, workers, cache_path, gain=1.00005, alloc=0.0, redist=0.99995):
    """Same as build_budget.sample + strictcost.strict, supporting arbitrary tm_degree."""
    bits, order, deg, step = settings
    nodes, _, cuts, AB = pre
    lam, C, ampl, ph, _ = geom(datum); amp = np.mean(abs(ampl))
    lo, hi, ds, _ = endpoints(lam, C, ampl, ph, np.array([101, 98]), 0)
    avail = hi - lo
    P = QMap(data['E']); inv = Inverse(P)
    n = 2; tasks = []
    for l, r in cuts:
        tasks.extend((i, i + 1, sg, 256) for i in range(n, n + r - l) for sg in (1, -1))
        n += r - l + 1
    if cache_path.exists():
        vals = pickle.load(open(cache_path, 'rb'))
    else:
        env = dict(E=Fraction(data['E']), bits=bits, order=order, deg=deg, step=Fraction(step),
                   hsets=[hparams(z, i) for i, z in enumerate(nodes)])
        with Pool(workers, initializer=init, initargs=(env,)) as pp:
            vals = {(i, j, sg): q for i, j, sg, q in pp.imap_unordered(ranges, tasks)}
        pickle.dump(vals, open(cache_path, 'wb'))

    # Measure total cost
    tot = []; n = 2
    for j, (l, r) in enumerate(cuts):
        arc = data['arcs'][j][l:r + 1]; mid = len(data['arcs'][j]) // 2 - l; gaps = []
        for ss, sg in enumerate([1, -1]):
            key = 'plus' if sg == 1 else 'minus'; pts = [v[key] for v in arc]; dot = 0.
            gradient = []
            for end in [0, 1]:
                fi = (j + end) % 2; f = data['fixed'][fi]; ct = chart(f)
                xy = ct.inverse(fl(coordinates(pts[-1 if end else 0] - f['c'], f['u'], f['s'])))
                sn = np.sign(float(coordinates(data['refs'][fi][2] - f['c'], f['u'], f['s'])[0] *
                                   coordinates(data['refs'][1 - fi][-3] - f['c'], f['u'], f['s'])[1]))
                gradient.append(sn * abs(float(cross(f['u'], f['s']))) *
                                np.linalg.solve((ct.V @ ct.jac(xy)).T, xy[::-1]) / amp)
            for interval, reverse in [(range(mid), False), (reversed(range(mid, len(arc) - 1)), True)]:
                row = gradient[int(reverse)]
                for k in interval:
                    i = n + k; q = nodes[i + 1]; f, J = P(pts[k], True)
                    true = fl(coordinates(f - pts[k + 1], q['u'], q['s'])) * [sg, -sg]
                    loss = np.maximum(true - vals[i, i + 1, sg], 1e-27)
                    a, b = loss + np.minimum(9 * loss, 2e-18)
                    M = np.linalg.inv(np.asarray([coordinates(J @ v, q['u'], q['s']) for v in [nodes[i]['u'], nodes[i]['s']]], float).T)[1] * [-1, 1]
                    if M @ [a, b] < 0:
                        if M[0] > 0: a = max(a, -1.03 * M[1] * b / M[0])
                        elif M[1] > 0: b = max(b, -1.03 * M[0] * a / M[1])
                    if not reverse: row = np.linalg.solve(fl(J).T, row)
                    dot += row @ fl(q['u'] * a - q['s'] * b)
                    if reverse: row = row @ fl(J)
            gaps.append(dot)
        n += r - l + 1; tot.append(gaps)
    prices = np.asarray(tot)
    budget = prices * gain + np.maximum(0., avail - prices * gain) * alloc
    print('measured cost', prices, 'available', avail, 'budget', budget, 'ratio', avail / prices, flush=True)
    if np.min(avail / prices) <= 1.0:
        print('WARNING: measured cost exceeds available clearance!', flush=True)

    # Apply strict displacements (exact same logic as strictcost.strict)
    from diagonal import vectors
    b = len(cuts)
    for j, (l, r) in enumerate(cuts):
        arc = data['arcs'][j][l:r + 1]; n_arc = len(arc); mid = (len(data['arcs'][j]) // 2) - l
        A_s, B_s = AB[j]; fg = data['fixed']
        def delta_action(end, pt, v):
            fi = (j + end) % 2; f = fg[fi]; chart_ = chart(f)
            sign = np.sign(float(coordinates(data['refs'][fi][2] - f['c'], f['u'], f['s'])[0] *
                                 coordinates(data['refs'][1 - fi][-3] - f['c'], f['u'], f['s'])[1]))
            xy = chart_.inverse(fl(coordinates(pt - f['c'], f['u'], f['s'])))
            dv = np.linalg.solve(chart_.jac(xy), fl(coordinates(v, f['u'], f['s'])))
            return sign * abs(float(cross(f['u'], f['s']))) * (xy @ dv[::-1]) / amp
        for ss, (sg, key) in enumerate([(1, 'plus'), (-1, 'minus')]):
            bdg = budget[j, ss]
            delta = []; Js = []; pts = [v[key] for v in arc]; dd = [None] * n_arc; dd[mid] = np.array([mp.mpf(0), mp.mpf(0)])
            for k in range(n_arc - 1):
                i = b + k; f, J = P(pts[k], True); Js.append(J)
                q = nodes[i + 1]
                true = fl(coordinates(f - pts[k + 1], q['u'], q['s'])) * np.array([sg, -sg])
                cost = np.maximum(true - np.array(vals[i, i + 1, sg]), 1e-27)
                a_c, bb_c = cost + np.minimum(9 * cost, 2e-18)
                M = fl(np.array([coordinates(J @ v, q['u'], q['s']) for v in [nodes[i]['u'], nodes[i]['s']]]).T)
                L = np.linalg.inv(M)[1] * [-1, 1]
                if L @ [a_c, bb_c] < 0:
                    if L[0] > 0: a_c = max(a_c, -1.03 * L[1] * bb_c / L[0])
                    elif L[1] > 0: bb_c = max(bb_c, -1.03 * L[0] * a_c / L[1])
                delta.append(sg * (q['u'] * a_c - q['s'] * bb_c))
            if redist:
                eye = np.eye(2); costs = np.zeros(n_arc - 1)
                g_v = np.array([mp.mpf(delta_action(0, pts[0], v)) for v in eye])
                for k in range(mid):
                    J = Js[k]; det = cross(*J.T)
                    g_v = g_v @ np.array([[J[1, 1], -J[0, 1]], [-J[1, 0], J[0, 0]]]) / det
                    costs[k] = float(sg * (g_v @ delta[k]))
                g_v = np.array([mp.mpf(delta_action(1, pts[-1], v)) for v in eye])
                for k in range(n_arc - 2, mid - 1, -1):
                    costs[k] = float(sg * (g_v @ delta[k])); g_v = g_v @ Js[k]
                uniform = bdg / costs.sum()
                relative = np.maximum(costs, 1e-20) / max(costs)
                h_w = np.minimum(5000., relative ** (-0.62))
                low_v, high_v = 0., uniform * 2
                for _ in range(45):
                    v_m = (high_v + low_v) / 2; gains = np.maximum(redist * uniform, v_m * h_w)
                    if gains @ costs > bdg: high_v = v_m
                    else: low_v = v_m
                gains = np.maximum(redist * uniform, low_v * h_w)
                delta = [v * g_i for v, g_i in zip(delta, gains)]
            for k in range(mid, n_arc - 1): dd[k + 1] = Js[k] @ dd[k] - delta[k]
            for k in range(mid - 1, -1, -1): dd[k] = coordinates(dd[k + 1] + delta[k], *Js[k].T)
            w0 = delta_action(0, pts[0], dd[0]); w1 = delta_action(1, pts[-1], dd[-1])
            gap = hi[j, ss] - lo[j, ss]; drift = (w0 - w1) * sg
            factor = bdg / drift
            edge = datum['arcs'][j]
            gapvec = edge[ss, 0, l + mid] - edge[ss, 1, l + mid]
            shift = -factor * (w0 + w1) / (2 * ds[j, ss])
            corrected = [None] * n_arc; corrected[mid] = pts[mid] + shift * gapvec
            for k in range(mid, n_arc - 1): corrected[k + 1] = P(corrected[k]) - factor * delta[k]
            for k in range(mid - 1, -1, -1): corrected[k] = inv(corrected[k + 1] + factor * delta[k])
            print(f'arc {j} corner {sg}: avail={gap:.8f} cost={drift:.8f} factor={factor:.8f}', flush=True)
            if sg == 1: plus = corrected
            else: minus = corrected
        for k, (p_c, q_c, v_c) in enumerate(zip(plus, minus, arc)):
            c_c = (p_c + q_c) / 2; d_c = (p_c - q_c) / 2
            u_c, s_c = vectors(dict(d=d_c, n=v_c['n']), A_s[k], B_s[k]); nodes[b + k] = dict(c=c_c, u=u_c, s=s_c)
        b += n_arc
    return pre, avail / prices


def macro_and_fit(g, d, pre, out_dir, settings, workers, ref_dir='trials/mfix5276', weights_try=(1.8, 2.5, 1.2, 3.5, 0.8)):
    from macro_balance import optimize
    bits, order, deg, step = settings
    M = Motion(g, d, pre)
    old = pickle.load(open('trials/c0529-ch.pkl', 'rb'))
    cert = read_cert('trials/ready0529')
    # Compute macro balance shifts for custom weights
    P = QMap(g['E']); ar = parts(pre); deltas = [parts(M.apply(v.reshape(2, 2) * 1e-5)) for v in np.eye(4)]
    rows = [[], []]; rhs = [[], []]; sgn = np.array([1, -1])
    for j, (ia, ib) in enumerate([(13, 15), (15, 13)]):
        h = 1 - j; k = [101, 98][j] - (pre[2][h][1] - ib - len(g['refs'][h]) // 2 + len(g['refs'][j]) // 2 - pre[2][j][0] - ia)
        for back in [0, 1]:
            src = (h, -ib - 1) if not back else (j, ia); tar = (j, ia) if not back else (h, -ib - 1)
            q = ar[src[0]][src[1]]; z = ar[tar[0]][tar[1]]
            ss = [v[src[0]][src[1]] for v in deltas]; tt = [v[tar[0]][tar[1]] for v in deltas]
            for m in ([k, k + 1] if not j else [k]):
                for side in [-1., 1.]:
                    for t in [-1., 0., 1.]:
                        a, b = (side, t) if not back else (t, side)
                        p = q['c'] + a * q['u'] + b * q['s']
                        if back: y, J = P(p * sgn, True, halves=2 * m); y = y * sgn; J = sgn[:, None] * J * sgn
                        else: y, J = P(p, True, halves=2 * m)
                        ab = coordinates(y - z['c'], z['u'], z['s']); sg = np.sign(float(ab[back]))
                        deriv = []
                        for u, v in zip(ss, tt):
                            dv = (u['c'] - q['c']) + a * (u['u'] - q['u']) + b * (u['s'] - q['s'])
                            dy = (v['c'] - z['c']) + ab[0] * (v['u'] - z['u']) + ab[1] * (v['s'] - z['s'])
                            deriv.append(float(coordinates(J @ dv - dy, z['u'], z['s'])[back]) * sg)
                        rows[j].append(deriv); rhs[j].append(float(sg * ab[back] - 1))
    shifts = []
    for weight in weights_try:
        A_lp = np.vstack([rows[0], np.array(rows[1]) * weight]); b_lp = np.r_[rhs[0], np.array(rhs[1]) * weight]
        o = linprog(np.r_[np.zeros(4), -1], A_ub=np.column_stack([-A_lp, np.ones(len(b_lp))]), b_ub=b_lp,
                    bounds=[(-15, 15)] * 4 + [(-.1, .05)], method='highs', options={'threads': 1, 'primal_feasibility_tolerance': 1e-10})
        if o.success:
            delta = o.x[:4]; actual = [min(np.array(h_v) + np.array(r_v) @ delta) for h_v, r_v in zip(rhs, rows)]
            print('macro physical balance', weight, actual, 'shift', delta * 1e-5, flush=True)
            shifts.append((weight, delta * 1e-5, actual))
    for weight, dx, mar in shifts:
        if min(mar) < 2e-8:
            continue
        pt = M.apply(dx.reshape(2, 2)); arms = []
        for j in [0, 1]:
            def seeds():
                yield transplant(old, g, parts(pt), cert, j, *[(13, 16), (11, 15)][j])
                for ia, ib in ([(13, 15), (12, 15), (12, 16), (14, 15), (12, 17)] if not j else [(15, 13), (17, 10), (16, 12), (11, 15), (13, 15)]):
                    r = seed_model(g, pt, j, ia, ib)
                    if r: yield r
            ans = fitarm(g, pt, j, seeds(), 0, 3e-9)
            if ans is None: break
            pt, arm = ans; arms.append(arm)
        if len(arms) == 2:
            z, es = build(g, parts(pt), arms)
            ov = overlaps(z)
            print('complete chain', len(z), 'overlap', ov[:4], flush=True)
            if len(z) > 200 or ov:
                continue
            raw_dir = str(out_dir / 'candidate-raw')
            cand_dir = str(out_dir / 'candidate')
            save(raw_dir, g, z, es, np.ones(len(z)), np.ones(len(z)), bits, order, deg, step)
            p_raw = Path(raw_dir, 'certificate.json'); doc = json.loads(p_raw.read_text())
            for i_e, j_e in es:
                if i_e > j_e + 30:
                    doc['hsets'][i_e]['segments'] = arms[int(j_e != 0)]['segments']
            p_raw.write_text(json.dumps(doc, indent=1) + '\n')
            from quickmesh import test
            if test(raw_dir, cand_dir, ref_dir):
                return True
    return False


if __name__ == '__main__':
    warnings.filterwarnings('ignore', category=OptimizeWarning)
    ap = argparse.ArgumentParser()
    ap.add_argument('energy')
    ap.add_argument('out_dir')
    ap.add_argument('--bits', type=int, default=96)
    ap.add_argument('--order', type=int, default=26)
    ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--step', default='3/11')
    ap.add_argument('--gain', type=float, default=1.00002)
    ap.add_argument('--workers', type=int, default=12)
    ap.add_argument('--weights', type=float, nargs=4, default=[0.00321251, 0.00277858, 0.00731625, 0.01455056])
    a = ap.parse_args()
    out = Path(a.out_dir); out.mkdir(parents=True, exist_ok=True)
    settings = (a.bits, a.order, a.deg, a.step)
    if (out / 'geometry-ch.pkl').exists():
        ch = pickle.load(open(out / 'geometry-ch.pkl', 'rb'))
        d = pickle.load(open(out / 'geometry-datum.pkl', 'rb'))
    else:
        ch, d = build_geometry(a.energy, out, 'runs/0.04605275/geometry-datum.pkl', a.weights)
    if (out / 'smooth.pkl').exists():
        pre = pickle.load(open(out / 'smooth.pkl', 'rb'))
    else:
        pre = smooth_shapes(ch, d, 'runs/0.04605275/geometry-ch.pkl', 'runs/0.04605275/smooth.pkl', out)
    pre, ratio = strict_deg(ch, d, pre, settings, a.workers, out / f'loss-{a.bits}-{a.order}-{a.deg}.pkl', gain=a.gain)
    pickle.dump(pre, open(out / 'strict-pre.pkl', 'wb'))
    if np.min(ratio) <= 1.0:
        raise SystemExit(1)
    ok = macro_and_fit(ch, d, pre, out, settings, a.workers)
    raise SystemExit(0 if ok else 1)
