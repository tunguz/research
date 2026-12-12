#!/usr/bin/env python3
"""Independent numerical re-check (verifier C3) of the provisional (numerically rejected) cores.

Question: is the edge set S realizable, i.e. are there orthonormal bases M_x (columns phi_{x,i}) of C^3 and a
positive diagonal G with phi_u^* G phi_v = 0 for every edge (u, v) of S, with g_max/g_min <= RMAX?
(G diagonal is WLOG by a unitary change of basis; scaling of G is irrelevant.)

Differences from the track's real3 (LM, G = diag(1, e^s1, e^s2), s = 7 tanh t, seeds 0.. / 7000..):
  * own vectorised residual/Jacobian code;
  * scipy least_squares method 'trf' with HARD box bounds on all three log-eigenvalues
    s_k in [-c, c], c = ln(RMAX)/2, so the box is exactly the region g_max/g_min <= RMAX (default RMAX = e^7,
    which contains the admissible region g_max/g_min <= 676 with margin) and the boundary is reachable;
  * edge residuals normalised by sqrt(phi_u^*G phi_u * phi_v^*G phi_v);
  * different random starts (Haar-like bases, uniform s in the box), seeds from a different base.
A set is called realizable if some start reaches max |normalised residual| < 1e-9 and orthonormality error
< 1e-9.  Positive controls: one-edge deletions of the cores (realizable by construction of the track's
deletion filter, if real3 was right).  Negative controls: the 29 cores with exact certificates.
usage: num_recheck.py MODE STARTS OUTNAME   (MODE in prov_active, exact_ctrl, pos_ctrl)
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2', 'steered', 'exact5x8')
OUT = os.path.join(ROOT, 'round2', 'verify', 'M1', 'C3-independent')
T0 = time.time()


def compress(edges):
    parts = sorted({w[0] for e in edges for w in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class Prob:
    def __init__(self, edges, P, c):
        self.P, self.c = P, c
        n = 3 * P
        self.n = n
        ia, ib, off, isg = [], [], [], []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    ia.append(3 * x + i); ib.append(3 * x + j); off.append(1.0 if i == j else 0.0); isg.append(0)
        self.nort = len(ia)
        for (x, i), (y, j) in edges:
            ia.append(3 * x + i); ib.append(3 * y + j); off.append(0.0); isg.append(1)
        self.ia, self.ib = np.array(ia), np.array(ib)
        self.off, self.isg = np.array(off), np.array(isg, dtype=bool)
        self.npair = len(ia)
        self.nvar = 6 * n + 3

    def unpack(self, z):
        n = self.n
        V = (z[:3 * n] + 1j * z[3 * n:6 * n]).reshape(n, 3)
        s = z[6 * n:6 * n + 3]
        return V, s

    def fun(self, z):
        V, s = self.unpack(z)
        g = np.exp(s)
        W = np.where(self.isg[:, None], g[None, :], 1.0)
        A, Bm = V[self.ia], V[self.ib]
        f = np.sum(np.conj(A) * W * Bm, axis=1) - self.off
        # normalisation of edge residuals
        nA = np.sqrt(np.sum(np.abs(A) ** 2 * W, axis=1).real)
        nB = np.sqrt(np.sum(np.abs(Bm) ** 2 * W, axis=1).real)
        scale = np.where(self.isg, 1.0 / np.maximum(nA * nB, 1e-300), 1.0)
        return np.concatenate([(f * scale).real, (f * scale).imag])

    def fun_raw(self, z):
        V, s = self.unpack(z)
        g = np.exp(s)
        W = np.where(self.isg[:, None], g[None, :], 1.0)
        A, Bm = V[self.ia], V[self.ib]
        return np.sum(np.conj(A) * W * Bm, axis=1) - self.off

    def jac_raw(self, z):
        """Jacobian of the un-normalised residuals (real block then imaginary block)."""
        n = self.n
        V, s = self.unpack(z)
        g = np.exp(s)
        W = np.where(self.isg[:, None], g[None, :], 1.0)
        A, Bm = V[self.ia], V[self.ib]
        J = np.zeros((self.npair, self.nvar), dtype=complex)
        rows = np.repeat(np.arange(self.npair), 3)
        k3 = np.tile(np.arange(3), self.npair)
        ca = (self.ia[:, None] * 3 + np.arange(3)[None, :]).ravel()
        cb = (self.ib[:, None] * 3 + np.arange(3)[None, :]).ravel()
        np.add.at(J, (rows, ca), (W * Bm).ravel())
        np.add.at(J, (rows, 3 * n + ca), (-1j * W * Bm).ravel())
        np.add.at(J, (rows, cb), (W * np.conj(A)).ravel())
        np.add.at(J, (rows, 3 * n + cb), (1j * W * np.conj(A)).ravel())
        sg = np.where(self.isg[:, None], np.conj(A) * g[None, :] * Bm, 0.0)
        np.add.at(J, (rows, 6 * n + k3), sg.ravel())
        return J

    def jac(self, z):
        # numerically safe: Jacobian of normalised residuals via product rule on f * scale
        n = self.n
        V, s = self.unpack(z)
        g = np.exp(s)
        W = np.where(self.isg[:, None], g[None, :], 1.0)
        A, Bm = V[self.ia], V[self.ib]
        f = np.sum(np.conj(A) * W * Bm, axis=1) - self.off
        J = self.jac_raw(z)
        nA2 = np.sum(np.abs(A) ** 2 * W, axis=1).real
        nB2 = np.sum(np.abs(Bm) ** 2 * W, axis=1).real
        scale = np.where(self.isg, 1.0 / np.sqrt(np.maximum(nA2 * nB2, 1e-300)), 1.0)
        # d scale = -1/2 scale * (d nA2 / nA2 + d nB2 / nB2) on edge rows
        dA = np.zeros((self.npair, self.nvar))
        rows = np.repeat(np.arange(self.npair), 3)
        k3 = np.tile(np.arange(3), self.npair)
        ca = (self.ia[:, None] * 3 + np.arange(3)[None, :]).ravel()
        cb = (self.ib[:, None] * 3 + np.arange(3)[None, :]).ravel()
        np.add.at(dA, (rows, ca), (2 * W * A.real).ravel())
        np.add.at(dA, (rows, 3 * n + ca), (2 * W * A.imag).ravel())
        np.add.at(dA, (rows, 6 * n + k3), (np.abs(A) ** 2 * W * self.isg[:, None]).ravel())
        dB = np.zeros((self.npair, self.nvar))
        np.add.at(dB, (rows, cb), (2 * W * Bm.real).ravel())
        np.add.at(dB, (rows, 3 * n + cb), (2 * W * Bm.imag).ravel())
        np.add.at(dB, (rows, 6 * n + k3), (np.abs(Bm) ** 2 * W * self.isg[:, None]).ravel())
        dscale = -0.5 * scale[:, None] * (dA / np.maximum(nA2, 1e-300)[:, None] + dB / np.maximum(nB2, 1e-300)[:, None])
        dscale[~self.isg] = 0.0
        Jn = J * scale[:, None] + f[:, None] * dscale
        return np.vstack([Jn.real, Jn.imag])

    def start(self, rng):
        Vs = []
        for x in range(self.P):
            Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            Q = Q * (np.diag(R) / np.abs(np.diag(R)))
            Vs.extend(Q.T)
        V = np.array(Vs)
        s = rng.uniform(-self.c, self.c, size=3)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), s])

    def solve(self, seed, max_nfev=600):
        rng = np.random.default_rng(seed)
        z0 = self.start(rng)
        lb = np.full(self.nvar, -np.inf); ub = np.full(self.nvar, np.inf)
        lb[-3:] = -self.c; ub[-3:] = self.c
        z0[-3:] = np.clip(z0[-3:], -self.c + 1e-9, self.c - 1e-9)
        r = least_squares(self.fun, z0, jac=self.jac, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15,
                          gtol=1e-15, max_nfev=max_nfev, x_scale='jac')
        z = r.x
        f = self.fun(z)
        npair = self.npair
        res = np.abs(f[:npair] + 1j * f[npair:])
        ort = float(res[:self.nort].max())
        edg = float(res[self.nort:].max()) if npair > self.nort else 0.0
        s = z[-3:]
        return ort, edg, float(np.exp(s.max() - s.min())), z


def test(edges, starts, seed0, c):
    ce, P = compress(edges)
    pb = Prob(ce, P, c)
    best = None
    for k in range(starts):
        try:
            ort, edg, ratio, z = pb.solve(seed0 + k)
        except Exception as ex:  # noqa
            continue
        sc = max(ort, edg)
        if best is None or sc < best[0]:
            best = (sc, ort, edg, ratio, k)
        if ort < 1e-9 and edg < 1e-9:
            return True, best
    return False, best


def main():
    mode, starts, name = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    rmax = float(sys.argv[4]) if len(sys.argv) > 4 else float(np.exp(7.0))
    c = np.log(rmax) / 2
    st = json.load(open(os.path.join(TRACK, 'state_5x8_final.json')))
    items = []
    if mode == 'prov_active':
        for k, pr in enumerate(st['provisional']):
            if pr.get('superseded_by_exact') is None:
                items.append((f'prov{k}', [tuple(map(tuple, e)) for e in pr['blocked']]))
    elif mode == 'exact_ctrl':
        for k, C in enumerate(st['cores']):
            items.append((f'exact{k}', [tuple(map(tuple, e)) for e in C]))
    elif mode == 'satmodel':
        fm = json.load(open(os.path.join(OUT, 'sat_recheck_glucose4.json')))['final_model']
        items.append(('glucose4_final_model_graph', [tuple(map(tuple, e)) for e in fm['edges']]))
    elif mode == 'pos_ctrl':
        rng = np.random.default_rng(12345)
        canon_set = lambda L: {tuple(sorted((tuple(u), tuple(v)))) for u, v in L}
        act = [k for k, pr in enumerate(st['provisional']) if pr.get('superseded_by_exact') is None
               and canon_set(pr['blocked']) != canon_set(pr['candidate'])]   # minimal numerical cores only
        for k in rng.choice(act, size=min(int(sys.argv[5]) if len(sys.argv) > 5 else 20, len(act)), replace=False):
            E = [tuple(map(tuple, e)) for e in st['provisional'][k]['blocked']]
            d = int(rng.integers(len(E)))
            items.append((f'prov{k}-minus-edge{d}', E[:d] + E[d + 1:]))
    shard = os.environ.get('SHARD')
    if shard:
        i, n = map(int, shard.split('/'))
        items = items[i::n]
    out = []
    path = os.path.join(OUT, name + '.json')
    if os.path.exists(path):          # resume: keep finished records
        out = json.load(open(path))['records']
    done = {r['label'] for r in out}
    for lab, E in items:
        if lab in done:
            continue
        t1 = time.time()
        ok, best = test(E, starts, 900001, c)
        rec = {'label': lab, 'edges': len(E), 'realizable': ok, 'best_maxres': best[0] if best else None,
               'best_ort': best[1] if best else None, 'best_edge': best[2] if best else None,
               'ratio_at_best': best[3] if best else None, 'start_index': best[4] if best else None,
               'seconds': round(time.time() - t1, 1)}
        out.append(rec)
        print(json.dumps(rec), flush=True)
        json.dump({'mode': mode, 'starts': starts, 'rmax': rmax, 'records': out}, open(path, 'w'), indent=1)
    print(f'done {mode}: {sum(r["realizable"] for r in out)} realizable of {len(out)} in {time.time() - T0:.0f}s',
          flush=True)


if __name__ == '__main__':
    main()
