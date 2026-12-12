#!/usr/bin/env python3
"""K4 part A (independent): random frames, exact latitude-integrated bad-set measure / proven bound,
six rules.  Own generators and seed.  Near-bound frames re-evaluated at higher order and with
scipy.quad (adaptive) on the same breakpoint partition.  Writes partA.json.  (NUMERICAL)"""
import os, json, time, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.integrate import quad
import k4lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
NFR = int(sys.argv[1]) if len(sys.argv) > 1 else 6000


def quad_measure(V, rule, s):
    K, a = L.caps(V, rule, s)
    hemi = L.is_hemi(rule)
    zlo = 0.0 if hemi else -1.0
    bps = L.breakpoints(K, a, zlo)
    f = lambda z: float(L._bad_len(np.array([z]), K, a)[0])
    A = 0.0
    for za, zb in zip(bps[:-1], bps[1:]):
        if zb - za > 1e-15:
            A += quad(f, za, zb, limit=400, epsabs=1e-14, epsrel=1e-13)[0]
    return A / (2 * np.pi if hemi else 4 * np.pi)


def random_spectrum(rng):
    u = rng.random()
    if u < 0.25:
        s2 = 1.0
    elif u < 0.45:
        s2 = 1.0 - 10 ** rng.uniform(-6, -1)
    else:
        s2 = rng.uniform(0.2, 1.0)
    s3 = 10 ** rng.uniform(-2.7, np.log10(s2))
    return np.array([1.0, s2, s3])


def random_frame(s, rng):
    u = rng.random()
    if u < 0.35:
        N = int(rng.integers(3, 9))
        V = L.genuine_frame(N, s, rng)
        assert L.resolves(V, s)
        return V, 'genuine N=%d' % N
    if u < 0.75:
        K = int(rng.integers(2, 8))
        return L.relaxed_frame(K, s, rng), 'relaxed K=%d' % K
    if u < 0.88:
        # two antipodal top-block outcomes (zone frames when s1 = s2), random q split
        V = L.relaxed_frame(2, s, rng, conc=10 ** rng.uniform(-1, 1))
        return V, 'relaxed K=2 (zone type)'
    base = L.frame_E(s) if rng.random() < 0.5 else L.frame_Ep(s)
    V = base + 0.05 * rng.random() * (rng.normal(size=base.shape) + 1j * rng.normal(size=base.shape))
    # re-project to a genuine frame: V <- V (V^dag-structure) normalised so that sum v v^dag = D
    M = V.T @ np.conj(V)
    w, U = np.linalg.eigh((M + M.conj().T) / 2)
    Mih = U @ np.diag(w ** -0.5) @ U.conj().T
    Dh = np.diag(np.sqrt(s))
    V = (Dh @ Mih @ V.T).T
    assert L.resolves(V, s, 1e-8)
    return V, 'perturbed extremal'


def main():
    rng = np.random.default_rng(424242)
    t0 = time.time()
    stats = {r: dict(n=0, n_positive=0, max_ratio=0.0, argmax=None) for r in L.RULES}
    near = []
    for it in range(NFR):
        s = random_spectrum(rng)
        V, kind = random_frame(s, rng)
        for r in L.RULES:
            rat = L.ratio(V, r, s, 32)
            st = stats[r]
            st['n'] += 1
            st['n_positive'] += int(rat > 0)
            if rat > st['max_ratio']:
                st['max_ratio'] = rat
                st['argmax'] = dict(s=list(s), kind=kind)
            if rat > 0.97:
                near.append((r, s, V, kind, rat))
    # special: zone frames at s1 = s2 (analytically exactly at the bound for symF/asymF/pdF when
    # both zone half-widths stay inside the sphere), incl. s3 = 0.218 as in recheck_A
    zones = []
    for s3 in (0.004, 0.0218, 0.11, 0.2181928628007632, 0.35, 0.6):
        s = np.array([1.0, 1.0, s3])
        for j in range(5):
            V = L.symmetry_rotate(L.relaxed_frame(2, s, rng, conc=10 ** rng.uniform(-0.5, 0.5)), s, rng)
            for r in ('symF', 'asymF', 'pdF', 'symH', 'asymH', 'pdH'):
                r96 = L.ratio(V, r, s, 96)
                zones.append(dict(rule=r, s3=s3, ratio_nG96=r96, ratio_nG48=L.ratio(V, r, s, 48),
                                  ratio_quad=quad_measure(V, r, s) / L.bound(r, s)))
    near_out = []
    for r, s, V, kind, rat in near:
        r96 = L.ratio(V, r, s, 96)
        rq = quad_measure(V, r, s) / L.bound(r, s)
        near_out.append(dict(rule=r, s=list(s), kind=kind, rows=len(V), ratio_nG32=rat, ratio_nG96=r96,
                             ratio_quad=rq))
    out = dict(label='numerical (independent latitude integration; own generators, seed 424242)',
               frames=NFR, stats=stats,
               near_bound_count=len(near_out),
               near_bound_max_nG96=max((d['ratio_nG96'] for d in near_out), default=None),
               near_bound_max_quad=max((d['ratio_quad'] for d in near_out), default=None),
               near_bound=near_out,
               zones_max_nG96=max(d['ratio_nG96'] for d in zones),
               zones_max_quad=max(d['ratio_quad'] for d in zones),
               zones_min_ratio_symF_asymF_pdF=min(d['ratio_nG96'] for d in zones if d['rule'] in ('symF', 'asymF', 'pdF')),
               zones=zones, seconds=time.time() - t0)
    json.dump(out, open(os.path.join(HERE, 'partA.json'), 'w'), indent=1, default=float)
    print('A stats', json.dumps(stats, default=float))
    print('near', len(near_out), out['near_bound_max_nG96'], out['near_bound_max_quad'])
    print('zones max', out['zones_max_nG96'], out['zones_max_quad'], 'min(symF/asymF/pdF)', out['zones_min_ratio_symF_asymF_pdF'])
    print('seconds', out['seconds'])


if __name__ == '__main__':
    main()
