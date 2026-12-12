#!/usr/bin/env python3
"""Core-free proof for the steered-basis model WITHOUT the distinct-ray assumption (track M1).

CNF = coincident_model.build(P, B) [split into sections base / coinc:c4 / coinc:zdef]
    + nonmax/symbreak.py lex-leader clauses + closure_enc.py clauses (no distinct-ray schemas).
Writes NAME.cnf.gz, NAME.varmap.json.gz, NAME.sections.json, NAME.json and (UNSAT) NAME.drat.gz.

usage: coinc_proof.py P B NAME [--out proof]
"""
import argparse
import gzip
import json
import os
import time

import m1util as U


def build(P, B, lex=True):
    import symbreak
    import cegar as CG
    import closure_enc as CE
    import coincident_model as CM
    cnf, ids, V, cross = CM.build(P, B, None, True)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))
    id2 = {i: o for o, i in ids.obj2id.items()}

    def kind(l):
        o = id2.get(abs(l))
        return o[0] if isinstance(o, tuple) and isinstance(o[0], str) else 'aux'
    base, c4, zdef = [], [], []
    for c in cnf.clauses:
        ks = [kind(l) for l in c]
        if 'P' in ks and 'z' in ks:
            zdef.append(list(c))
        elif 'P' in ks:
            c4.append(list(c))
        else:
            base.append(list(c))
    sections = [['base', len(base)], ['coinc:c4', len(c4)], ['coinc:zdef', len(zdef)]]
    clauses = base + c4 + zdef
    lc = symbreak.clauses(P, ev, ids) if lex else []
    clauses += lc
    sections.append(['lex', len(lc)])
    for name, cl in CE.Enc(P, ev, ids, 3, 2, 2, distinct=False).clauses().items():
        clauses += cl
        sections.append(['closure:' + name, len(cl)])
    sections += [['full', 0], ['lazy', 0]]
    return clauses, sections, ids


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('name')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'proof'))
    ap.add_argument('--no-lex', action='store_true', help='no symmetry breaking (symmetry-free proof)')
    ap.add_argument('--no-cross', action='store_true', help='skip the glucose4 cross-check')
    a = ap.parse_args()
    from pysat.solvers import Solver
    t0 = time.time()
    clauses, sections, ids = build(a.P, a.B, lex=not a.no_lex)
    nv = max(abs(l) for c in clauses for l in c)
    os.makedirs(a.out, exist_ok=True)
    base = os.path.join(a.out, a.name)
    with gzip.open(base + '.cnf.gz', 'wt') as f:
        f.write(f'c PC-1816 track M1: {a.P}x{a.B} steered-basis model without the distinct-ray assumption '
                f'(coincident_model) + lex + closure CNF (no distinct-ray schemas), no cores\n')
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    with gzip.open(base + '.varmap.json.gz', 'wt') as f:
        json.dump({str(i): o for o, i in ids.obj2id.items() if i <= nv}, f)
    json.dump(sections, open(base + '.sections.json', 'w'))
    info = {'P': a.P, 'B': a.B, 'model': 'coincident_model.build (no distinct-ray assumption)', 'lex': not a.no_lex,
            'closure': {'L': 3, 'PM': 2, 'PJ': 2, 'distinct': False}, 'cores': 0, 'lazy_images': 0,
            'vars': nv, 'clauses': len(clauses), 'sections': sections, 'runs': []}
    for sname, proof in (('cadical195', True),) + (() if a.no_cross else (('glucose4', False),)):
        t1 = time.time()
        s = Solver(name=sname, bootstrap_with=clauses, with_proof=proof)
        ok = s.solve()
        rec = {'solver': sname, 'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t1, 1)}
        if proof and ok is False:
            pr = s.get_proof()
            with gzip.open(base + '.drat.gz', 'wt') as f:
                for line in pr:
                    f.write(line.strip() + '\n')
            rec['proof'] = os.path.relpath(base + '.drat.gz', U.HERE)
            rec['proof_lines'] = len(pr)
        s.delete()
        info['runs'].append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(info, open(base + '.json', 'w'), indent=1)
    print(f'done in {time.time() - t0:.1f}s; sections {sections[:4]}')


if __name__ == '__main__':
    main()
