#!/usr/bin/env python3
"""Numerical probe (track M2): residual of closure-irrefutable 5x8 branch candidates that the algebraic
converter did NOT certify, as the conditioning bound SMAX grows (G = diag(1, e^s1, e^s2), |s| <= SMAX).
A residual falling like e^(-2 SMAX) is the 'realizable only as G degenerates' signature of A2/A3.
usage: smax_probe.py --n 10 --out logs/smax_probe.json"""
import argparse, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import creal2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=10)
    ap.add_argument('--starts', type=int, default=12)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    rows = json.load(open(os.path.join(HERE, 'logs/open_attack_first5.json')))['rows'] + \
        json.load(open(os.path.join(HERE, 'logs/open_attack_rest.json')))['rows']
    fail = [r for r in rows if not r.get('exact')][:a.n]
    out = []
    for r in fail:
        nc = r['numerical_core']
        E = [tuple(map(tuple, p)) for p in nc['E']]
        C = [tuple(map(tuple, p)) for p in nc['C']]
        row = {'open_index': r['open_index'], 'E': len(E), 'C': len(C), 'res2': {}}
        for smax in (5.0, 7.0, 9.0, 11.0):
            creal2.real3.SMAX = smax
            ok, c, z, pb = creal2.test(5, E, C, starts=a.starts, seed0=31)
            row['res2'][str(smax)] = float(c)
        out.append(row)
        print(json.dumps(row), flush=True)
    json.dump({'rows': out, 'note': 'numerical cores of uncertified candidates; residual^2 vs SMAX'}, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
