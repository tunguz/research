#!/usr/bin/env python3
"""Fresh, non-incremental solve of the coincident-ray model with exactly certified cores (track M2).

Formula = cmodel.build(P, B, coinc=True, tri_extra=True, general_t3=True)
        + lex-leader clauses on the edge variables (nonmax/symbreak.py), unless --no-lex
        + the full relabelling orbit of every core:
            --b2      the 25 edge-only cores of track B2 (attack/exact/cegar4x11/state_fresh.json;
                      every certificate re-checked first with attack/exact/certify/check_certificates.py
                      AND with this track's check_coinc.py)
            --state   cores learned by cegar_c.py (certificates re-checked with check_coinc.py)
Writes DIMACS (gz), CaDiCaL's DRAT proof (gz) with --proof, a JSON summary, and cross-solves.

usage: final_c.py --P 4 --B 11 --b2 [--state S --cert-dir D] --name NAME [--proof] [--cross glucose4,minisat22]
"""
import argparse
import gzip
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M          # noqa: E402
import cclosure as CC       # noqa: E402
import check_coinc as CK    # noqa: E402


def load_cores(a):
    cores = []
    src = []
    if a.b2:
        sys.path.insert(0, CC.CERTIFY)
        import check_certificates as CKB1
        b2dir = os.path.join(CC.ROOT, 'attack', 'exact', 'cegar4x11')
        st2 = json.load(open(os.path.join(b2dir, 'state_fresh.json')))
        for k, inf in enumerate(st2['core_info']):
            cert = json.load(open(os.path.join(b2dir, 'certificates', inf['cert_file'])))
            CKB1.check_certificate(cert, {'B2': st2['cores']})
            assert not cert['assumptions'].get('distinct_rays')
            core = {'E': [M.vk(tuple(p[0]), tuple(p[1])) for p in st2['cores'][k]], 'C': [], 'N': []}
            CK.check(cert, core)            # this track's independent checker as well
            cores.append(core)
            src.append(f'B2:{k}')
    if a.state:
        st = json.load(open(a.state))
        for k, cj in enumerate(st['cores']):
            cert = json.load(open(os.path.join(a.cert_dir, st['core_info'][k]['cert_file'])))
            CK.check(cert, cj)
            cores.append({key: [M.vk(tuple(p[0]), tuple(p[1])) for p in cj[key]] for key in ('E', 'C', 'N')})
            src.append(f'M2:{k}')
    return cores, src


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--b2', action='store_true')
    ap.add_argument('--state', default=None)
    ap.add_argument('--cert-dir', default=None)
    ap.add_argument('--no-lex', action='store_true')
    ap.add_argument('--proof', action='store_true')
    ap.add_argument('--cross', default='')
    ap.add_argument('--name', required=True)
    ap.add_argument('--out', default=os.path.join(HERE, 'proof'))
    a = ap.parse_args()
    from pysat.solvers import Solver
    cores, src = load_cores(a)
    print(f'{len(cores)} cores loaded, all certificates re-checked', flush=True)
    clauses, pool, info = M.build(a.P, a.B, coinc=True, tri_extra=True, general_t3=True)
    nbase = len(clauses)
    if not a.no_lex:
        clauses += M.lex_clauses(a.P, pool)
    nlex = len(clauses) - nbase
    nimg = 0
    for core in cores:
        for img in M.images(core, a.P):
            clauses.append(M.block_clause(img, pool))
            nimg += 1
    nv = max(abs(l) for c in clauses for l in c)
    os.makedirs(a.out, exist_ok=True)
    cnf_path = os.path.join(a.out, f'{a.name}.cnf.gz')
    with gzip.open(cnf_path, 'wt') as f:
        f.write(f'c PC-1816 track M2: {a.P}x{a.B} coincident-ray steered-basis model, {len(cores)} exact cores, '
                f'{"no lex" if a.no_lex else "lex-leader"}\n')
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    rec = {'P': a.P, 'B': a.B, 'cores': len(cores), 'core_sources': src, 'lex': not a.no_lex, 'vars': nv,
           'clauses': len(clauses), 'base_clauses': nbase, 'lex_clauses': nlex, 'image_clauses': nimg,
           'cnf': os.path.relpath(cnf_path, HERE), 'runs': []}
    print(json.dumps({k: v for k, v in rec.items() if k not in ('runs', 'core_sources')}), flush=True)

    def run(name, proof):
        t0 = time.time()
        s = Solver(name=name, bootstrap_with=clauses, with_proof=proof)
        ok = s.solve()
        r = {'solver': name, 'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t0, 1)}
        if proof and not ok:
            pr = s.get_proof()
            pth = os.path.join(a.out, f'{a.name}.drat.gz')
            with gzip.open(pth, 'wt') as f:
                for line in pr:
                    f.write(line.strip() + '\n')
            r['proof'] = os.path.relpath(pth, HERE)
            r['proof_lines'] = len(pr)
        if ok:
            E, C, g = M.decode(s.get_model(), pool, info)
            r['model'] = {'E': [[list(u), list(v)] for u, v in E], 'C': [[list(u), list(v)] for u, v in C], 'groups': g}
        s.delete()
        print(json.dumps({k: v for k, v in r.items() if k != 'model'}), flush=True)
        return r

    rec['runs'].append(run('cadical195', a.proof))
    for nm in [x for x in a.cross.split(',') if x]:
        rec['runs'].append(run(nm, False))
    json.dump(rec, open(os.path.join(a.out, f'{a.name}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
