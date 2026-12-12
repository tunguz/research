#!/usr/bin/env python3
"""Independent check that the maximum-price word set found when re-pricing a
stored best dual is really excludable by ONE Bob setting at some state of the piece,
so that the Farley bound of that dual cannot exceed sum(mu)/mu(T) (numerical, cvxpy).

Independent pieces: the 21 steered rays are rebuilt from the definition
(standard basis + diag(1,1,zeta^b) F, b = 0..5, a = conj(u)) and matched to the
track's ray list; special lines (common perpendiculars of two distinct rays) and
the cone C(T) are rebuilt here; the witness state is re-checked against the 552
float cuts, the piece's extra half-spaces and PSD.  Only the word <-> outcome
indexing (itertools.product order) and the generator bitmask E are taken from
the track's geometry.
Usage: indep_bestset.py REPRICE_JSON CKPT EXTRA_JSON_OR_None"""
import itertools
import json
import os
import sys

import numpy as np
import cvxpy as cp

F2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, F2)
from geom import Geometry  # noqa: E402
from oracle import hmat  # noqa: E402


def my_rays():
    w = np.exp(2j * np.pi / 3)
    z = np.exp(1j * np.pi / 3)
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    bases = [np.eye(3, dtype=complex)] + [np.diag([1, 1, z ** b]) @ F for b in range(6)]
    return [[np.conj(B[:, k]) for k in range(3)] for B in bases]


def same(u, v):
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9


def main():
    rep = json.load(open(sys.argv[1]))
    ck = json.load(open(sys.argv[2]))
    extra = sys.argv[3]
    geo = Geometry()
    mine = my_rays()
    flat = [v for B in mine for v in B]
    # match track rays to independent rays (as bases)
    match = []
    for x in range(7):
        trk = [geo.rays_f[3 * x + o] for o in range(3)]
        ok = any(all(any(same(t, m) for m in B) for t in trk) for B in mine)
        match.append(ok)
    rays = [np.asarray(geo.rays_f[i], dtype=complex) for i in range(21)]   # indexed (x, o) -> 3x + o
    # every track ray must be one of my rays
    all_in = all(any(same(r, m) for m in flat) for r in rays)
    # my special lines
    lines = []
    for i, j in itertools.combinations(range(21), 2):
        v = np.conj(np.cross(rays[i], rays[j]))
        v = v / np.linalg.norm(v)
        if not any(same(v, u) for u in lines):
            lines.append(v)
    E = int(rep['best_E_hex'], 16)
    T = [i for i in range(geo.nw) if (E & ~geo.elig[i]) == 0]
    mu = np.zeros(geo.nw)
    for k, v in ck['mu'].items():
        mu[int(k)] = v
    muT = float(sum(mu[i] for i in T))
    words = [geo.words[i] for i in T]
    # generators valid for T (independently): lines orthogonal to some ray of every word
    def hits(v, word):
        return any(abs(np.vdot(rays[3 * x + o], v)) < 1e-9 for x, o in enumerate(word))
    L = [v for v in lines if all(hits(v, wd) for wd in words)]
    common = [s for s in range(21) if all(wd[s // 3] == s % 3 for wd in words)]
    G0 = hmat(rep['best_set_witness_G_hvec'])
    # region membership of the witness
    cuts = [hmat(c['H']) for c in json.load(open(os.path.join(F2, 'data', 'wcuts_exact_c1_float.json')))['cuts']]
    ex = [hmat(x) for x in json.load(open(extra))] if extra != 'None' else []
    cut_min = min(float(np.real(np.trace(H @ G0))) / np.linalg.norm(H) for H in cuts)
    ex_min = min([float(np.real(np.trace(X @ G0))) / np.linalg.norm(X) for X in ex]) if ex else None
    eig_min = float(np.linalg.eigvalsh(G0).min())
    # SDP: min ||G0 - X||_F over X in C(T) (independent cone)
    c = cp.Variable(len(L), nonneg=True) if L else None
    Xs = []
    P = []
    for s in common:
        a = rays[s]
        # orthonormal basis of a-perp
        q, _ = np.linalg.qr(np.column_stack([a, np.eye(3)[:, 0], np.eye(3)[:, 1]]))
        B = q[:, 1:3]
        Y = cp.Variable((2, 2), hermitian=True)
        P.append(Y >> 0)
        Xs.append(B @ Y @ B.conj().T)
    expr = 0
    if L:
        expr = sum(c[k] * np.outer(L[k], L[k].conj()) for k in range(len(L)))
    for X in Xs:
        expr = expr + X
    t = cp.Variable()
    prob = cp.Problem(cp.Minimize(t), P + [cp.norm(G0 - expr, 'fro') <= t])
    prob.solve(solver=cp.CLARABEL)
    # also the margin version: max s with G0 - s I in C(T)
    res = {'reprice_file': sys.argv[1], 'bases_match_definition': match, 'all_track_rays_in_definition': all_in,
           'n_special_lines_independent': len(lines), 'n_words_in_T': len(T), 'mu_T': muT,
           'logged_cap': ck.get('best_cap'), 'n_lines_valid_for_T': len(L), 'common_rays': common,
           'witness_min_normalised_cut_value': cut_min, 'witness_min_extra_value': ex_min,
           'witness_min_eig': eig_min, 'witness_dist_3G_minus_I': float(np.linalg.norm(3 * G0 - np.eye(3))), 'witness_trace': float(np.trace(G0).real),
           'dist_witness_to_C_T': float(t.value) if t.value is not None else None, 'sdp_status': prob.status}
    out = os.path.join(OUT, 'indep_bestset_%s.json' % os.path.basename(sys.argv[1]).replace('reprice_', '').replace('.json', ''))
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
