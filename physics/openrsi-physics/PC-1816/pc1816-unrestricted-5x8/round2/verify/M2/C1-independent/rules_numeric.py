#!/usr/bin/env python3
"""Numerical sanity test (my own generator) of the rule clauses of indep_encode.Enc (R1', R2, R3', Q1-Q5)
on structured random geometric configurations: K > 0 (sometimes with a repeated eigenvalue),
K-orthonormal settings built to create orthogonalities, eigenbasis-aligned settings, duplicated
settings and shared rays.  E and C are read off numerically (tolerance 1e-9 on normalized vectors);
every rule clause is evaluated.  Label: numerical.
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_encode as IE  # noqa: E402


def rand_K(rng):
    U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    ev = rng.uniform(0.3, 3.0, size=3)
    if rng.random() < 0.3:
        ev[1] = ev[0]
    return (U * ev) @ U.conj().T, U


def complete_K_basis(K, y0, wish, rng):
    """K-orthonormal basis starting with y0; y1 Hermitian-orthogonal to `wish` if given."""
    def kn(v):
        return v / np.sqrt((v.conj() @ K @ v).real)
    y0 = kn(y0)
    a = K @ y0                       # y1 must satisfy y1^* (K y0) = 0
    if wish is not None:
        y1 = np.cross(a.conj(), wish.conj())    # orthogonal (Hermitian) to a and to wish
        if np.linalg.norm(y1) < 1e-8:
            y1 = None
    else:
        y1 = None
    if y1 is None:
        r = rng.normal(size=3) + 1j * rng.normal(size=3)
        y1 = r - (a.conj() @ r) / (a.conj() @ a) * a
    y1 = kn(y1)
    y2 = np.cross((K @ y0).conj(), (K @ y1).conj())
    y2 = kn(y2)
    return np.stack([y0, y1, y2])


def gen_config(P, rng):
    K, U = rand_K(rng)
    S = []
    for x in range(P):
        mode = rng.choice(['eig', 'dup', 'share', 'orth', 'orth', 'orth', 'rand'])
        if x == 0 or mode == 'rand':
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            w, V = np.linalg.eigh(K)
            Kmh = (V / np.sqrt(w)) @ V.conj().T
            Y = (Kmh @ Q).T
        elif mode == 'eig':
            Y = U.T.copy()
            Y = np.stack([y / np.sqrt((y.conj() @ K @ y).real) for y in Y])
            if rng.random() < 0.5:
                Y = complete_K_basis(K, Y[rng.integers(3)], None, rng)
        elif mode == 'dup':
            Y = S[rng.integers(len(S))][rng.permutation(3)] * np.exp(1j * rng.uniform(0, 6.3, size=(3, 1)))
        elif mode == 'share':
            Z = S[rng.integers(len(S))]
            y0 = Z[rng.integers(3)]
            wishv = S[rng.integers(len(S))][rng.integers(3)] if rng.random() < 0.7 else None
            Y = complete_K_basis(K, y0, wishv, rng)
        else:   # orth: y0 orthogonal to a chosen earlier vector, y1 orthogonal to another one
            Z1 = S[rng.integers(len(S))][rng.integers(3)]
            Z2 = S[rng.integers(len(S))][rng.integers(3)] if rng.random() < 0.8 else None
            if rng.random() < 0.5 and len(S) >= 1:
                Z3 = S[rng.integers(len(S))][rng.integers(3)]
                y0 = np.cross(Z1.conj(), Z3.conj())
                if np.linalg.norm(y0) < 1e-8:
                    y0 = rng.normal(size=3) + 1j * rng.normal(size=3)
            else:
                r = rng.normal(size=3) + 1j * rng.normal(size=3)
                y0 = r - (Z1.conj() @ r) / (Z1.conj() @ Z1) * Z1
            Y = complete_K_basis(K, y0, Z2, rng)
        S.append(Y[rng.permutation(3)])
    return K, S


def relations(P, S, tol=1e-9):
    E, C = set(), set()
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                u = S[x][i] / np.linalg.norm(S[x][i])
                v = S[y][j] / np.linalg.norm(S[y][j])
                ip = abs(u.conj() @ v)
                if ip < tol:
                    E.add(((x, i), (y, j)))
                if abs(1 - ip) < tol:
                    C.add(((x, i), (y, j)))
    return E, C


def main():
    rng = np.random.default_rng(424242)
    P = 4
    en = IE.Enc(P, 10 ** 6, rules=True)
    rule_fams = {'R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5'}
    # clauses of the rule families only (they come first in en.cls, in family order)
    fam_seq = []
    for f in ['R2', 'R1', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5']:
        fam_seq += [f] * en.fam.get(f, 0)
    rule_cls = en.cls[:len(fam_seq)]
    inv = {}
    for p in en.cross:
        inv[en.E(*p)] = ('E', p)
        inv[en.C(*p)] = ('C', p)
    assert all(abs(l) in inv for cl in rule_cls for l in cl)
    stats = {'configs': 0, 'violations': 0, 'E_total': 0, 'C_total': 0, 'premise_hits': {}, 'viol_examples': []}
    for trial in range(4000):
        K, S = gen_config(P, rng)
        E, C = relations(P, S)
        stats['configs'] += 1
        stats['E_total'] += len(E)
        stats['C_total'] += len(C)
        val = {}
        for p in en.cross:
            val[en.E(*p)] = p in E
            val[en.C(*p)] = p in C
        for cl, f in zip(rule_cls, fam_seq):
            neg_true = all(val[-l] for l in cl if l < 0)
            if neg_true:
                stats['premise_hits'][f] = stats['premise_hits'].get(f, 0) + 1
            if not any((val[l] if l > 0 else not val[-l]) for l in cl):
                stats['violations'] += 1
                if len(stats['viol_examples']) < 5:
                    stats['viol_examples'].append({'family': f, 'clause': [inv[abs(l)] for l in cl]})
    print(json.dumps(stats, default=str))
    json.dump(stats, open(os.path.join(HERE, 'rules_numeric.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
