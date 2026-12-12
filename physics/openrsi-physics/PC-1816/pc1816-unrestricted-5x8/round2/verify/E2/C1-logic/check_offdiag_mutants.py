#!/usr/bin/env python3
"""Floating-point cross-check of the 'offdiag x5' clique mutants that indep_verify
accepted: are they genuinely valid certificates (so that acceptance is correct)?"""
import copy, json, os, sys
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify as V
import negctrl_mine as N
rays, bases, keys = V.build_library()
acc = json.load(open(os.path.join(HERE, 'negctrl_mine_out.json')))['clique_mutants_accepted']
recs = {}
for fn in ('results/clique7.jsonl', 'results/clique7_retry.jsonl'):
    for l in open(os.path.join(V.E2, fn)):
        r = json.loads(l)
        if r.get('all_pairs_certified') and len(r['clique_numeric']) >= 7:
            recs[tuple(r['idx'])] = r
w = complex(-0.5, np.sqrt(3) / 2)
out = []
for name, idx in acc:
    r = recs[tuple(idx)]
    pc = r['pair_certificates'][7]
    Hs = N.inflate_off(pc['certificate']['H'], 5)
    H = np.array([[float(Fr(p)) + float(Fr(q)) * w for p, q in row] for row in Hs])
    w1, w2 = pc['pair']
    R1 = [np.array([V.to_c(t) for t in rays[bases[idx[x]][w1[x]]]]) for x in range(7)]
    R2 = [np.array([V.to_c(t) for t in rays[bases[idx[x]][w2[x]]]]) for x in range(7)]
    mins = []
    nplanes = 0
    for a in R1:
        for b in R2:
            c = np.cross(a, b)
            if np.linalg.norm(c) < 1e-9:
                an = a / np.linalg.norm(a)
                Qm, _ = np.linalg.qr(np.column_stack([an, np.eye(3)]))
                B = Qm[:, 1:3]
                mins.append(np.linalg.eigvalsh(B.conj().T @ H @ B).min()); nplanes += 1
            else:
                v = c.conj() / np.linalg.norm(c)
                mins.append((v.conj() @ H @ v).real)
    out.append({'idx': idx, 'trace': float(np.trace(H).real), 'min_form': float(min(mins)), 'n_planes': nplanes,
                'orig_n_planes': pc['certificate'].get('n_planes')})
    print(out[-1])
json.dump(out, open(os.path.join(HERE, 'check_offdiag_mutants_out.json'), 'w'), indent=1)
