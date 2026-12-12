#!/usr/bin/env python3
"""C4-stress: an independent realizability attack on numerical cores (own code, own
parametrization; nothing imported from the track).

Unknowns: Alice bases U_x = GramSchmidt(A_x) (exactly unitary, columns = measurement vectors
phi_{x,i}); state G = diag(1, s2^2, s3^2) on the admissible region s1 = 1 >= s2 >= s3,
s2 + s3 >= 1 (closure; a realization counts only with slack s2 + s3 - 1 > 1e-8),
s3 >= 1/(2m), m = 13:
    s3 = h + (1-h) sin^2 p,  s2 = lo + (1-lo) sin^2 q,  lo = max(s3, 1-s3),  h = 1/26.
Residuals: Re/Im of phi_a^* G phi_b for every core edge (G-adjacency; derived from the
steered vectors Lambda conj(phi), whose ordinary inner product is conj(phi_a^* G phi_b)).
Coincident rays are allowed (no distinctness term).  Levenberg-Marquardt (MINPACK) with a
batched central-difference Jacobian.  A realization: sum of squared residuals < 1e-20
strictly inside the triangle condition.

Usage: python -B indep_real.py --which new|lowres|pc --starts N --out file.json
"""
import argparse, json, os, sys, time
import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
TR = os.path.join(ROOT, 'attack/state/cegar5x8')
TOL, INTERIOR, M = 1e-20, 1e-8, 13


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class Prob:
    def __init__(self, edges, P, m=M, delta=0.0):
        self.P = P
        self.delta = delta
        self.h = 1.0 / (2 * m)
        self.ia = np.array([3 * u[0] + u[1] for u, v in edges])
        self.ib = np.array([3 * v[0] + v[1] for u, v in edges])
        self.E = len(edges)
        self.n = 18 * P + 2
        self.mres = max(2 * self.E, self.n)

    def state(self, p, q):
        h = self.h
        s3 = h + (1 - h) * np.sin(p) ** 2
        lo = np.maximum(s3, 1 - s3 + self.delta)
        s2 = lo + (1 - lo) * np.sin(q) ** 2
        return s2, s3

    def params_from_state(self, s2, s3):
        h = self.h
        p = np.arcsin(np.sqrt(np.clip((s3 - h) / (1 - h), 0, 1)))
        lo = max(s3, 1 - s3 + self.delta)
        q = np.arcsin(np.sqrt(np.clip((s2 - lo) / max(1 - lo, 1e-300), 0, 1)))
        return p, q

    def vectors(self, Z):
        """Z: (B, n) -> V: (B, 3P, 3) rows = phi_{x,i}, g: (B, 3)."""
        P = self.P
        A = (Z[:, :9 * P] + 1j * Z[:, 9 * P:18 * P]).reshape(-1, P, 3, 3)   # [b, x, i, k]: vector i
        v0 = A[:, :, 0, :]
        v0 = v0 / np.linalg.norm(v0, axis=-1, keepdims=True)
        a1 = A[:, :, 1, :]
        v1 = a1 - np.sum(v0.conj() * a1, -1, keepdims=True) * v0
        v1 = v1 / np.linalg.norm(v1, axis=-1, keepdims=True)
        a2 = A[:, :, 2, :]
        v2 = a2 - np.sum(v0.conj() * a2, -1, keepdims=True) * v0 - np.sum(v1.conj() * a2, -1, keepdims=True) * v1
        v2 = v2 / np.linalg.norm(v2, axis=-1, keepdims=True)
        V = np.stack([v0, v1, v2], axis=2).reshape(-1, 3 * P, 3)
        s2, s3 = self.state(Z[:, 18 * P], Z[:, 18 * P + 1])
        g = np.stack([np.ones_like(s2), s2 ** 2, s3 ** 2], -1)
        return V, g, s2, s3

    def resb(self, Z):
        V, g, _, _ = self.vectors(Z)
        val = np.sum(V[:, self.ia, :].conj() * g[:, None, :] * V[:, self.ib, :], -1)
        R = np.zeros((Z.shape[0], self.mres))
        R[:, :self.E] = val.real
        R[:, self.E:2 * self.E] = val.imag
        return R

    def fun(self, z):
        return self.resb(z[None, :])[0]

    def jac(self, z):
        eps = 1e-6
        I = np.eye(self.n) * eps
        Rp = self.resb(z[None, :] + I)
        Rm = self.resb(z[None, :] - I)
        return ((Rp - Rm) / (2 * eps)).T

    def info(self, z):
        V, g, s2, s3 = self.vectors(z[None, :])
        s2, s3 = float(s2[0]), float(s3[0])
        V = V[0]
        # least distance between rays of different settings (coincidence diagnostic)
        P = self.P
        dmin = 9.0
        for a in range(3 * P):
            for b in range(3 * P):
                if a // 3 < b // 3:
                    ov = abs(np.vdot(V[a], V[b]))
                    dmin = min(dmin, 1 - ov)
        return {'s2': s2, 's3': s3, 'triangle_slack': s2 + s3 - 1, 'min_ray_dist_across': dmin}


def lm(pb, z0, nfev):
    r = least_squares(pb.fun, z0, jac=pb.jac, method='lm', max_nfev=nfev, xtol=3e-16, ftol=3e-16, gtol=3e-16)
    return float(np.sum(r.fun ** 2)), r.x, pb.info(r.x)


def interior_retry(edges, P, x, c, inf, nfev):
    """A zero found on the excluded triangle edge: re-solve from it with the state forced
    strictly inside (slack >= delta)."""
    for delta in (1e-6, 1e-4, 1e-3, 1e-2):
        pbd = Prob(edges, P, delta=delta)
        z = x.copy()
        lo = max(inf['s3'], 1 - inf['s3'] + delta)
        s2 = min(1.0, max(inf['s2'], lo + 1e-12))
        z[18 * P], z[18 * P + 1] = pbd.params_from_state(s2, inf['s3'])
        try:
            c2, x2, inf2 = lm(pbd, z, nfev)
        except Exception:  # noqa
            continue
        if c2 < TOL and inf2['triangle_slack'] > INTERIOR:
            return c2, x2, inf2, delta
    return None


def solve(edges, P, starts, seed, nfev=3000, polish=3, polish_nfev=20000):
    pb0 = Prob(edges, P)
    pbi = Prob(edges, P, delta=1e-3)
    rng = np.random.default_rng(seed)
    best = []
    found = None
    edge_zeros = 0
    t0 = time.time()
    for k in range(starts):
        pb = pb0 if k % 2 == 0 else pbi
        z0 = np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, size=2)])
        try:
            c, x, inf = lm(pb, z0, nfev)
        except Exception:  # noqa
            continue
        best.append((c, x, inf))
        if c < TOL and inf['triangle_slack'] > INTERIOR:
            found = (c, x, inf, k + 1)
            break
        if c < TOL:
            edge_zeros += 1
            rr = interior_retry(edges, P, x, c, inf, nfev)
            if rr is not None:
                found = (rr[0], rr[1], rr[2], f'{k + 1} (interior retry, delta {rr[3]})')
                break
    best.sort(key=lambda t: t[0])
    pol = []
    if found is None:
        for c, x, inf in best[:polish]:
            try:
                c2, x2, inf2 = lm(pb0, x, polish_nfev)
            except Exception:  # noqa
                continue
            pol.append((c2, x2, inf2))
            if c2 < TOL and inf2['triangle_slack'] > INTERIOR:
                found = (c2, x2, inf2, 'polish')
                break
    allr = best + pol
    allr.sort(key=lambda t: t[0])
    inter = [t for t in allr if t[2]['triangle_slack'] > 1e-4 and t[2]['s3'] > 1.0 / 26 + 1e-4]
    out = {'starts_run': len(best), 'time_s': time.time() - t0,
           'realized': found is not None, 'zeros_on_excluded_edge': edge_zeros,
           'best_cost': allr[0][0] if allr else None, 'best_info': allr[0][2] if allr else None,
           'best_interior_cost': inter[0][0] if inter else None,
           'best_interior_info': inter[0][2] if inter else None}
    if found is not None:
        out['realization'] = {'cost': found[0], 'info': found[2], 'after': found[3], 'z': found[1].tolist()}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--which', default='new')
    ap.add_argument('--starts', type=int, default=60)
    ap.add_argument('--pc-starts', type=int, default=20)
    ap.add_argument('--out', required=True)
    ap.add_argument('--limit', type=int, default=1000)
    ap.add_argument('--minutes', type=float, default=20)
    a = ap.parse_args()
    T0 = time.time()
    st = json.load(open(os.path.join(TR, 'results/coincident_state.json')))
    ci = st['core_info']
    idx = []
    if a.which == 'new':
        idx = [k for k in range(160, len(ci)) if ci[k]['kind'] != 'exact']
    elif a.which == 'lowres':
        idx = sorted([k for k in range(160) if ci[k]['kind'] != 'exact'], key=lambda k: ci[k]['residual2'])
    idx = idx[:a.limit]
    results = []
    for n, k in enumerate(idx):
        if time.time() - T0 > 60 * a.minutes:
            break
        C = st['cores'][k]
        ce, Pc = compress(C)
        rec = {'core_index': k, 'it': ci[k]['it'], 'n_edges': len(C), 'settings': Pc,
               'track_residual2': ci[k].get('residual2'), 'track_state': ci[k].get('state')}
        # positive control: core minus one edge (track's deletion filter found these realizable)
        rng = np.random.default_rng(1000 + k)
        drop = int(rng.integers(len(ce)))
        sub = ce[:drop] + ce[drop + 1:]
        sub_c, Ps = compress(sub)
        pc = solve(sub_c, Ps, a.pc_starts, seed=k * 7 + 1, polish=2, polish_nfev=8000)
        rec['pc_minus_edge'] = {'dropped': drop, 'realized': pc['realized'], 'best_cost': pc['best_cost'],
                                'info': pc.get('realization', {}).get('info') or pc['best_info'],
                                'after': pc.get('realization', {}).get('after'), 'time_s': pc['time_s']}
        r = solve(ce, Pc, a.starts, seed=k * 7 + 3)
        r.pop('realization', None) if not r['realized'] else None
        rec['core'] = r
        results.append(rec)
        json.dump({'which': a.which, 'starts': a.starts, 'results': results, 'elapsed_s': time.time() - T0},
                  open(a.out, 'w'), indent=1, default=float)
        print(f"core {k} (it {ci[k]['it']}, {len(C)} edges, {Pc} settings): PC(-1 edge) realized={pc['realized']} "
              f"[{pc['time_s']:.0f}s]; core realized={r['realized']} best={r['best_cost']:.2e} "
              f"s=({r['best_info']['s2']:.4f},{r['best_info']['s3']:.4f}) slack={r['best_info']['triangle_slack']:.2e} "
              f"best_interior={r['best_interior_cost']} track={ci[k].get('residual2'):.2e} [{r['time_s']:.0f}s]", flush=True)


if __name__ == '__main__':
    main()
