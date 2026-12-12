#!/usr/bin/env python3
"""(1) Mutation test: the independent checker must reject corrupted certificates.
(2) Numerical semantics test of the coordinate conventions used by indep_check.py.
usage: python mutation_and_semantics.py CERT_DIR CORES_JSON"""
import copy
import glob
import json
import os
import random
import sys

import numpy as np
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic  # noqa: E402


def run_one(cert, cores):
    idx = cert['source']['core_index']
    core_edges = {frozenset((ic.V(u), ic.V(v))) for u, v in cores[idx]}
    cert_edges = {frozenset((ic.V(u), ic.V(v))) for u, v in cert['edges']}
    ic.req(cert_edges <= core_edges, 'edge not in core')
    ic.req(cert['assumptions'].get('distinct_rays') is False, 'distinct')
    facts = ic.verify_facts(cert, cert_edges)
    if cert['method'] == 'combinatorial':
        ic.verify_contradiction(cert, facts)
    else:
        ic.verify_algebraic(cert, facts)


def mutations(cert, rng):
    out = []
    if cert['method'] == 'algebraic':
        ps = cert['positivstellensatz']
        c = copy.deepcopy(cert)
        c['mode'] = 'A' if cert.get('mode', 'B') == 'B' else 'B'
        out.append(('flip_mode', c))
        c = copy.deepcopy(cert)
        t = rng.randrange(len(ps['terms']))
        c['positivstellensatz']['terms'][t]['coef'] = str(2 * Fraction(ps['terms'][t]['coef']) + 1)
        out.append(('term_coef', c))
        c = copy.deepcopy(cert)
        t = rng.randrange(len(ps['terms']))
        del c['positivstellensatz']['terms'][t]
        out.append(('drop_term', c))
        c = copy.deepcopy(cert)
        mu = rng.randrange(len(ps['multipliers']))
        c['positivstellensatz']['multipliers'][mu]['part'] = 'im' if ps['multipliers'][mu]['part'] == 're' else 're'
        out.append(('swap_part', c))
        c = copy.deepcopy(cert)
        mu = rng.randrange(len(ps['multipliers']))
        p = c['positivstellensatz']['multipliers'][mu]['poly']
        p[0][1] = str(-Fraction(p[0][1]) if Fraction(p[0][1]) != 0 else 1)
        out.append(('mult_sign', c))
        c = copy.deepcopy(cert)
        r = rng.randrange(len(cert['residuals']))
        c['residuals'][r]['m'] += 1
        out.append(('residual_m', c))
        c = copy.deepcopy(cert)
        nonref = [i for i, e in enumerate(cert['expressions']) if e['rule'] != 'REF']
        i = rng.choice(nonref)
        e = c['expressions'][i]
        if e['rule'] == 'PROPX':
            e['k'] += 1
        else:
            e['m'][0] += 1
        out.append(('expr_power', c))
        c = copy.deepcopy(cert)
        c['phase_fix'] = not cert.get('phase_fix', False)
        out.append(('toggle_phase_fix', c))
        c = copy.deepcopy(cert)
        for t in c['positivstellensatz']['terms']:
            t['atoms'] = [('sq3' if a in ic.STRICT else a) for a in t['atoms']]
        out.append(('no_strict_atoms', c))
    # fact-level mutations (both methods)
    c = copy.deepcopy(cert)
    edge_facts = [f for f in cert['facts'] if f['rule'] == 'edge']
    f = rng.choice(edge_facts)
    c['edges'] = [e for e in c['edges'] if frozenset((ic.V(e[0]), ic.V(e[1]))) != frozenset((ic.V(f['a']), ic.V(f['b'])))]
    out.append(('drop_used_edge', c))
    c = copy.deepcopy(cert)
    perps = [i for i, f in enumerate(cert['facts']) if f['rule'] == 'perp']
    i = rng.choice(perps)
    c['facts'][i]['k'] += 1
    out.append(('perp_k', c))
    c = copy.deepcopy(cert)
    trans = [i for i, f in enumerate(cert['facts']) if f['rule'] == 'transfer']
    if trans:
        i = rng.choice(trans)
        c['facts'][i]['m'] += 1
        out.append(('transfer_m', c))
    c = copy.deepcopy(cert)
    i = rng.choice(perps)
    c['facts'][i]['indep'] = {'kind': 'distinct_rays'}
    out.append(('indep_distinct', c))
    return out


def semantics_test(rng, trials=200):
    """K PD, settings K-orthonormal; coordinates in reference basis S (S^*KS = I).
    Check a^*K^m b = a_vec^* N^(m-1) b_vec, K_power(n, mode)(X) is a positive multiple of the
    coordinate matrix of K^n, and CROSS gives a multiple of v_vec."""
    worst = 0.0
    for _ in range(trials):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        K = A @ A.conj().T + 0.3 * np.eye(3)
        L = np.linalg.cholesky(np.linalg.inv(K))  # L L^* = K^-1
        U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        S = L @ U  # S^* K S = U^* L^* K L U = I since K = (L L^*)^-1
        assert np.allclose(S.conj().T @ K @ S, np.eye(3))
        N = np.linalg.solve(S, K @ S)
        assert np.allclose(N, N.conj().T)
        a = rng.normal(size=3) + 1j * rng.normal(size=3)
        b = rng.normal(size=3) + 1j * rng.normal(size=3)
        av, bv = np.linalg.solve(S, a), np.linalg.solve(S, b)
        for m in range(-3, 4):
            lhs = a.conj() @ np.linalg.matrix_power(K, m) @ b
            rhs = av.conj() @ np.linalg.matrix_power(N, m - 1) @ bv
            worst = max(worst, abs(lhs - rhs) / (1 + abs(lhs)))
        for mode, Xn in (('B', N), ('A', np.linalg.inv(N))):
            vals = {'d0': Xn[0, 0].real, 'd1': Xn[1, 1].real, 'd2': Xn[2, 2].real,
                    'a01': Xn[0, 1].real, 'b01': Xn[0, 1].imag, 'a02': Xn[0, 2].real,
                    'b02': Xn[0, 2].imag, 'a12': Xn[1, 2].real, 'b12': Xn[1, 2].imag}
            pt = [vals[g] for g in ('d0', 'd1', 'd2', 'a01', 'b01', 'a02', 'b02', 'a12', 'b12')]
            for n in range(-3, 4):
                Mp = ic.K_power(n, mode)
                Mn = np.array([[complex(float(Mp[r][c].re(*pt)), float(Mp[r][c].im(*pt))) for c in range(3)]
                               for r in range(3)])
                Kn = np.linalg.matrix_power(N, n)
                ratio = Mn[0, 0] / Kn[0, 0]
                assert abs(ratio.imag) < 1e-8 * abs(ratio) and ratio.real > 0, (mode, n, ratio)
                worst = max(worst, np.abs(Mn - ratio * Kn).max() / np.abs(Mn).max())
            # atoms positive
            for nm, p in ic.STRICT.items():
                assert float(p(*pt)) > 0, nm
        # CROSS: build v with v^* K^m1 w1 = 0 and v^* K^m2 w2 = 0
        m1, m2 = rng.integers(-2, 3, size=2)
        w1 = rng.normal(size=3) + 1j * rng.normal(size=3)
        w2 = rng.normal(size=3) + 1j * rng.normal(size=3)
        r1 = np.linalg.matrix_power(K, int(m1)) @ w1
        r2 = np.linalg.matrix_power(K, int(m2)) @ w2
        v = np.conj(np.cross(r1, r2))  # v^* r_i = 0
        sc = np.linalg.norm(v) * (np.linalg.norm(r1) + np.linalg.norm(r2))
        assert abs(v.conj() @ r1) < 1e-9 * sc and abs(v.conj() @ r2) < 1e-9 * sc
        vv, w1v, w2v = (np.linalg.solve(S, t) for t in (v, w1, w2))
        u1 = np.linalg.matrix_power(N, int(m1) - 1) @ w1v
        u2 = np.linalg.matrix_power(N, int(m2) - 1) @ w2v
        c = np.conj(np.cross(u1, u2))
        lam = (vv.conj() @ c) / (vv.conj() @ vv)
        worst = max(worst, np.abs(c - lam * vv).max() / np.abs(c).max())
    return worst


def main():
    cdir, cores_file = sys.argv[1], sys.argv[2]
    cores = json.load(open(cores_file))['cores']
    rng = random.Random(12345)
    total = rejected = 0
    unexpected = []
    for fn in sorted(glob.glob(os.path.join(cdir, 'P4_core*.json'))):
        cert = json.load(open(fn))
        run_one(cert, cores)  # original must pass
        for rep in range(3):
            for name, mc in mutations(cert, rng):
                total += 1
                try:
                    run_one(mc, cores)
                    unexpected.append((os.path.basename(fn), name))
                except (ic.Bad, AssertionError, KeyError, ValueError, IndexError, TypeError, ZeroDivisionError):
                    rejected += 1
    print(f'mutations: {rejected}/{total} rejected; accepted (inspect): {unexpected}')
    worst = semantics_test(np.random.default_rng(7))
    print(f'semantics test: worst relative deviation {worst:.2e}')
    json.dump({'mutations_total': total, 'mutations_rejected': rejected, 'accepted': unexpected,
               'semantics_worst_rel_dev': worst}, open('mutation_and_semantics.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
