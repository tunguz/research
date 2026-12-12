#!/usr/bin/env python3
"""Step 1 (upper bound): the 12 integer-cover columns (hex masks read from the
track's data file, input only).  For each column T:
  * E(T) = generators (special lines / ray planes) valid for every word of T,
    computed with my own geometry;
  * primal SOCP: min ||I - S||_F, S in C(E(T)) -> explicit decomposition;
  * least-squares polish of the residual inside the span of the used
    generators, then check c >= 0, X PSD (min eigenvalues reported);
  * build the Bob POVM effects (c_j v_j v_j^H, U_a X_a U_a^H), check
    sum = I, PSD, and recompute from the DEFINITION which words the POVM
    excludes (every nonzero effect annihilates some ray of the word).
Then check the union of the excluded sets is all 729 words.
Label: numerical (explicit floating-point POVMs)."""
import json, sys, time, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L


def coords(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real, M[0, 1].real, M[0, 1].imag,
                     M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def excluded_by_povm(g, effects, zero_tol):
    """Words excluded by the POVM {effects}, straight from the definition."""
    R = np.array(g.rays)                          # 18 x 3
    vals = np.array([[np.real(np.vdot(a, F @ a)) for a in R] for F in effects])   # nE x 18
    W = np.array(g.words)
    excl = np.ones(g.nw, bool)
    for e in range(len(effects)):
        z = vals[e] < zero_tol                     # rays annihilated by effect e
        # word compatible with effect e iff none of its rays is annihilated
        ann = np.zeros(g.nw, bool)
        for x in range(g.m):
            for o in range(3):
                if z[3 * x + o]:
                    ann |= (W[:, x] == o)
        excl &= ann
    pos = vals[vals >= zero_tol]
    return excl, float(vals[vals < zero_tol].max()) if (vals < zero_tol).any() else 0.0, float(pos.min()) if pos.size else None


if __name__ == '__main__':
    t0 = time.time()
    g = L.Geometry()
    cg = json.load(open(os.path.join(L.FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
    masks = [int(h, 16) for h in cg['int_cover_hex']]
    union = 0
    for x in masks:
        union |= x
    allw = (1 << g.nw) - 1
    out = {'n_columns': len(masks), 'sizes': [bin(x).count('1') for x in masks],
           'union_is_all_729_words': union == allw, 'no_bits_beyond_729': (union >> g.nw) == 0, 'columns': []}
    union_excl = np.zeros(g.nw, bool)
    for k, x in enumerate(masks):
        mb = g.from_int(x)
        E = g.gens_containing(mb)
        idx = [q for q in range(g.ng) if (E >> q) & 1]
        dist, Ls, c, Ps, Xs = g.decomposition(E)
        # polish: least squares correction in the span of the used generators
        cols = []
        for j in Ls:
            v = g.lines[j]; cols.append(coords(np.outer(v, v.conj())))
        for p in Ps:
            U = g.planes[p]; u0, u1 = U[:, 0], U[:, 1]
            cols += [coords(np.outer(u0, u0.conj())), coords(np.outer(u1, u1.conj())),
                     coords(np.outer(u0, u1.conj()) + np.outer(u1, u0.conj())),
                     coords(1j * np.outer(u0, u1.conj()) - 1j * np.outer(u1, u0.conj()))]
        A = np.array(cols).T
        x0 = []
        if Ls:
            x0 += list(c)
        for X in Xs:
            x0 += [X[0, 0].real, X[1, 1].real, X[0, 1].real, X[0, 1].imag]
        x0 = np.array(x0)
        Iv = coords(np.eye(3, dtype=complex))
        r0 = Iv - A @ x0
        dx = np.linalg.lstsq(A, r0, rcond=None)[0]
        x1 = x0 + dx
        # effects
        effects = []
        cmin = None
        nL = len(Ls)
        for q, j in enumerate(Ls):
            v = g.lines[j]
            cj = x1[q]
            cmin = cj if cmin is None else min(cmin, cj)
            if cj > 1e-10:
                effects.append(cj * np.outer(v, v.conj()))
        xmin = None
        for q, p in enumerate(Ps):
            pv, rv, qr, qi = x1[nL + 4 * q: nL + 4 * q + 4]
            X = np.array([[pv, qr + 1j * qi], [qr - 1j * qi, rv]])
            ev = np.linalg.eigvalsh(X)
            xmin = ev.min() if xmin is None else min(xmin, ev.min())
            if ev.max() > 1e-10:
                U = g.planes[p]
                effects.append(U @ X @ U.conj().T)
        Ssum = sum(effects)
        resid = float(np.abs(Ssum - np.eye(3)).max())
        effmin = min(np.linalg.eigvalsh((F + F.conj().T) / 2).min() for F in effects)
        excl, maxzero, minpos = excluded_by_povm(g, effects, 1e-9)
        covers = bool(np.all(excl[mb]))
        union_excl |= excl
        rec = {'col': k, 'size': int(mb.sum()), 'n_lines_valid': len(Ls), 'n_planes_valid': len(Ps),
               'socp_dist': dist, 'resid_after_polish': resid, 'min_line_coeff': None if cmin is None else float(cmin),
               'min_plane_eig': None if xmin is None else float(xmin), 'n_effects': len(effects),
               'min_effect_eig': float(effmin), 'max_value_on_annihilated_rays': maxzero,
               'min_value_on_other_rays': minpos, 'povm_excludes_whole_column': covers,
               'povm_excluded_count': int(excl.sum())}
        out['columns'].append(rec)
        print(json.dumps(rec), flush=True)
    out['union_of_povm_exclusions_is_all'] = bool(union_excl.all())
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open('step1_cover.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'columns'}))
