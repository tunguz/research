#!/usr/bin/env python3
"""End-to-end semantic test of certificates against numerical realizations of subgraphs.

For a certified core C and a one-edge-deleted subgraph C - e that is numerically realizable,
every certificate item whose derivation does NOT use edge e must hold at the realization:
  REL(a,b,m):  a^* K^m b = 0;   PROP(a,b,k): a parallel to K^k b;
  algebraic:   V(v) (evaluated at the realization's X in the reference-setting coordinates)
               parallel to the true coordinate vector of v (or zero); residuals r = 0.
And the Positivstellensatz right-hand side must be > 0 (so some needed residual is nonzero,
which requires the deleted edge to be needed).  This checks the meaning of the rules and of the
coordinate conventions (mode A/B, K-power exponents, REF) on real data, independently of both
checkers.  Numerical (double precision); tolerances logged.
"""
import json
import sys

import numpy as np
from scipy.optimize import least_squares

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C5-independent')
import indep_realizer as IR  # noqa: E402

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify/certificates/'


def vt(x):
    return (int(x[0]), int(x[1]))


def realize(P, edges, seed, sb=4.0, starts=10):
    """Returns K (3x3) and dict vertex -> vector for the subgraph on original labels."""
    ce, Pc = IR.compress(edges)
    parts = sorted({u[0] for e in edges for u in e})
    pr = IR.Prob(Pc, ce, sb)
    lb = np.full(pr.n, -np.inf); ub = np.full(pr.n, np.inf); lb[:2], ub[:2] = -sb, sb
    best = None
    for st in range(starts):
        rng = np.random.default_rng(seed + 31 * st)
        z0 = rng.normal(size=pr.n); z0[:2] = rng.uniform(-1.5, 1.5, size=2)
        r = least_squares(pr.res, z0, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                          max_nfev=3000, x_scale='jac')
        c = float(np.sum(pr.res(r.x) ** 2))
        if best is None or c < best[0]:
            best = (c, r.x)
        if c < 1e-26:
            break
    c, z = best
    D, Us = pr.unpack(z)
    D = D / D.max()
    K = np.diag(1.0 / D)
    vec = {}
    rng = np.random.default_rng(seed + 99)
    for x in range(P):
        if x in parts:
            U = Us[parts.index(x)]
        else:  # unconstrained setting: any orthonormal basis
            U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        for i in range(3):
            vec[(x, i)] = np.sqrt(D) * U[:, i]  # v = D^{1/2} phi  (K = D^-1)
    return c, K, vec, float(D.max() / D.min())


def kpow(K, n):
    w, V = np.linalg.eigh(K)
    return (V * w ** n) @ V.conj().T


def fact_deps(cert):
    F = {f['id']: f for f in cert['facts']}
    deps = {}
    for f in cert['facts']:
        s = set()
        if f['rule'] == 'edge':
            s.add(frozenset([vt(f['a']), vt(f['b'])]))
        for q in f['premises']:
            s |= deps[q]
        if f['rule'] == 'perp' and f['indep']['kind'] == 'rel':
            s |= deps[f['indep']['fact']]
        deps[f['id']] = s
    return F, deps


def eval_cpoly(terms, xv):
    tot = 0j
    for t in terms:
        mono = t[0]
        c = complex(float(__import__('fractions').Fraction(t[1])),
                    float(__import__('fractions').Fraction(t[2])) if len(t) > 2 else 0.0)
        p = 1.0
        for k, e in enumerate(mono):
            if e:
                p *= xv[k] ** e
        tot += c * p
    return tot


ATOMS = None


def atom_vals(X):
    adj = np.linalg.det(X) * np.linalg.inv(X)
    X2 = X @ X
    A2 = adj @ adj
    m = lambda M, i, j: (M[i, i] * M[j, j] - M[i, j] * M[j, i]).real
    vals = {'d0': X[0, 0].real, 'd1': X[1, 1].real, 'd2': X[2, 2].real,
            'm01': m(X, 0, 1), 'm02': m(X, 0, 2), 'm12': m(X, 1, 2), 'det': np.linalg.det(X).real,
            'q0': X2[0, 0].real, 'q1': X2[1, 1].real, 'q2': X2[2, 2].real,
            'n01': m(X2, 0, 1), 'n02': m(X2, 0, 2), 'n12': m(X2, 1, 2),
            'p0': A2[0, 0].real, 'p1': A2[1, 1].real, 'p2': A2[2, 2].real}
    xv = [X[0, 0].real, X[1, 1].real, X[2, 2].real, X[0, 1].real, X[0, 1].imag, X[0, 2].real, X[0, 2].imag,
          X[1, 2].real, X[1, 2].imag]
    for k in range(3, 9):
        vals[f'sq{k}'] = xv[k] ** 2
    return vals, xv


def test(cert_file, core_edges, seed):
    cert = json.load(open(CERT + cert_file))
    P = cert['P']
    core_edges = [tuple(map(tuple, e)) for e in cert['edges']]  # use the certificate's own labels
    F, deps = fact_deps(cert)
    out = []
    for drop in range(len(core_edges)):
        e = frozenset([vt(core_edges[drop][0]), vt(core_edges[drop][1])])
        sub = core_edges[:drop] + core_edges[drop + 1:]
        res2, K, vec, condD = realize(P, sub, seed + drop)
        rec = {'cert': cert_file, 'dropped_edge': drop, 'realization_residual2': res2, 'condD': condD}
        # facts
        worst_rel = worst_prop = 0.0
        n_tested = n_skipped = 0
        for f in cert['facts']:
            if e in deps[f['id']]:
                n_skipped += 1
                continue
            n_tested += 1
            a, b = vec[vt(f['a'])], vec[vt(f['b'])]
            if f['type'] == 'REL':
                m = f['m']
                Km = kpow(K, m / 2.0)
                val = abs(np.vdot(Km @ a, Km @ b)) / (np.linalg.norm(Km @ a) * np.linalg.norm(Km @ b))
                worst_rel = max(worst_rel, val)
            else:
                kb = kpow(K, f['k']) @ b
                s = np.sqrt(max(0.0, 1 - abs(np.vdot(a, kb)) ** 2 / (np.vdot(a, a).real * np.vdot(kb, kb).real)))
                worst_prop = max(worst_prop, s)
        rec.update({'facts_tested': n_tested, 'facts_depending_on_dropped_edge': n_skipped,
                    'worst_rel_cosine': worst_rel, 'worst_prop_sine': worst_prop})
        if cert['method'] == 'algebraic':
            R = cert['reference']
            mode = cert.get('mode', 'B')
            B = np.column_stack([vec[(R, i)] for i in range(3)])
            # K-orthonormalize the reference columns (they are K-orthogonal already)
            B = B / np.sqrt(np.real(np.einsum('ij,ik,kj->j', B.conj(), K, B)))
            Binv = np.linalg.inv(B)
            N = Binv @ K @ B
            X = N if mode == 'B' else np.linalg.inv(N)
            herm_err = float(np.abs(X - X.conj().T).max() / np.abs(X).max())
            X = (X + X.conj().T) / 2
            vals, xv = atom_vals(X)
            coords = {v: Binv @ vec[v] for v in vec}
            # expression dependencies
            edeps = {}
            worst_par = 0.0
            n_expr = 0
            for s in cert['expressions']:
                v = vt(s['v'])
                if s['rule'] == 'REF':
                    edeps[v] = set(); continue
                if s['rule'] == 'PROPX':
                    d = set(deps[s['prop']]) | edeps[vt(s['w'])]
                else:
                    d = set().union(*[deps[r] for r in s['rels']]) | edeps[vt(s['w'][0])] | edeps[vt(s['w'][1])]
                edeps[v] = d
                if e in d:
                    continue
                Vv = np.array([eval_cpoly(comp, xv) for comp in s['expr']])
                cv = coords[v]
                if np.linalg.norm(Vv) < 1e-12 * max(1.0, np.abs(xv).max()) ** 6:
                    continue  # lambda = 0 allowed
                sn = np.sqrt(max(0.0, 1 - abs(np.vdot(Vv, cv)) ** 2 / (np.vdot(Vv, Vv).real * np.vdot(cv, cv).real)))
                worst_par = max(worst_par, sn)
                n_expr += 1
            worst_res = 0.0
            n_res = 0
            nonzero_needed = 0
            res_vals = []
            for r in cert['residuals']:
                d = set(deps[r['rel']]) | edeps[vt(r['a'])] | edeps[vt(r['b'])]
                val = eval_cpoly(r['poly'], xv)
                scale = 1.0 + sum(abs(complex(float(__import__('fractions').Fraction(t[1])), 0)) for t in r['poly']) * max(1.0, np.abs(xv).max()) ** 8
                res_vals.append(val)
                if e in d:
                    nonzero_needed += abs(val) > 1e-9
                    continue
                worst_res = max(worst_res, abs(val) / scale)
                n_res += 1
            # Positivstellensatz RHS at the realization
            rhs = 0.0
            for t in cert['positivstellensatz']['terms']:
                p = float(__import__('fractions').Fraction(t['coef']))
                for nm in t['atoms']:
                    p *= vals[nm]
                rhs += p
            pos_atoms_ok = all(vals[k] > 0 for k in vals if not k.startswith('sq'))
            rec.update({'X_hermitian_err': herm_err, 'expressions_tested': n_expr, 'worst_expr_sine': worst_par,
                        'residuals_tested': n_res, 'worst_residual_rel': worst_res,
                        'residuals_on_dropped_edge_nonzero': int(nonzero_needed),
                        'psatz_rhs_at_realization': rhs, 'all_positive_atoms_positive': bool(pos_atoms_ok),
                        'phase_fix': bool(cert.get('phase_fix'))})
        out.append(rec)
        print(json.dumps(rec), flush=True)
    return out


def main():
    base = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
    p4 = json.load(open(base + '/nonmax/results/cegar_P4B11_state.json'))['cores']
    x4 = json.load(open(base + '/attack/exact/certify/exact_cegar_X4_state.json'))['cores']
    jobs = [('P4_core001.json', p4[1]), ('P4_core008.json', p4[8]), ('P4_core019.json', p4[19]),
            ('P4_core013.json', p4[13]), ('X4_core000.json', x4[0])]
    if len(sys.argv) > 2:
        extra = sys.argv[2].split(',')
        for fn in extra:
            tag, k = fn[:2], int(fn[7:10])
            src = {'P4': p4, 'X4': x4}.get(tag)
            if src is None:
                src = json.load(open(base + '/nonmax/results/cegar_B8_state.json'))['cores']
            jobs.append((fn, src[k]))
    allr = []
    for fn, core in jobs:
        allr += test(fn, [tuple(map(tuple, e)) for e in core], 4242)
    json.dump(allr, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
