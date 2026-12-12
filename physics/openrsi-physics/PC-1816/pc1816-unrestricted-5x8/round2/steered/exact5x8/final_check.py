#!/usr/bin/env python3
"""Track M1: fresh, non-incremental re-solve of the exact-only formula of a loop state.

Formula = nonmax/graph_sat.py build(P, B, None, tri_extra=True, symbreak=False)       [section base]
        + nonmax/symbreak.py lex-leader clauses                                       [section lex]
        + closure_enc.py clauses with the state's parameters (schema order fixed)     [section closure:*]
        + all relabelled images (cegar.images) of every certified core on <= full_max settings
                                                                                      [section full]
        + the recorded lazy images (each re-derived from its core by its relabelling)  [section lazy]
Nothing else (no provisional, temporary or diversity clause).  Every certificate is re-checked
with B1's standalone checker (matched against its saved core) before the CNF is written.

Writes NAME.cnf.gz, NAME.varmap.json.gz (variable id -> semantic object), NAME.sections.json and,
with --proof, CaDiCaL's DRAT proof NAME.drat.gz.

usage: final_check.py STATE_JSON [--proof] [--cross glucose4] [--out proof] [--name P5B8_M1] [--no-lex]
"""
import argparse
import gzip
import json
import os
import time

import m1util as U


def build_formula(st, cert_dir, check=True, lex=True, provisional=None):
    """provisional: None (exact formula only) or a list of provisional indices whose blocks are added as
    explicit premises (sections prov_full / prov_lazy): the formula is then UNSAT only conditionally on
    those numerically rejected cores being unrealizable."""
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import check_certificates as CK
    import closure_enc as CE
    P, B, tag = st['P'], st['B'], st['tag']
    cores = st['cores']
    if check:
        for k, info in enumerate(st['core_info']):
            cert = json.load(open(os.path.join(cert_dir, info['cert_file'])))
            CK.check_certificate(cert, {tag: cores})
            assert cert['source']['core_index'] == k and cert['source']['tag'] == tag
    cnf, ids, V, cross = GS.build(P, B, None, True, False)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    sections = []
    clauses = [list(c) for c in cnf.clauses]
    sections.append(['base', len(clauses)])
    if lex:
        lc = symbreak.clauses(P, ev, ids)
        clauses += lc
        sections.append(['lex', len(lc)])
    cp = st['closure']
    enc = CE.Enc(P, ev, ids, cp['L'], cp['PM'], cp['PJ'], distinct=cp['distinct'])
    for name, cl in enc.clauses().items():
        clauses += cl
        sections.append(['closure:' + name, len(cl)])
    nfull = 0
    for k, C in enumerate(cores):
        Ce = U.edges_from_json(C)
        if U.nparts(Ce) <= st['full_max']:
            for img in CG.images(Ce, P):
                clauses.append([-ev(u, v) for u, v in img])
                nfull += 1
    sections.append(['full', nfull])
    nlazy = 0
    for li in st['lazy_images']:
        core = U.edges_from_json(cores[li['core']])
        img = U.apply_relabel(core, li['relabel'])
        assert img == U.edges_from_json(li['edges']), 'lazy image does not match its relabelled core'
        clauses.append([-ev(u, v) for u, v in img])
        nlazy += 1
    sections.append(['lazy', nlazy])
    if provisional is not None:
        want = set(provisional)
        pf, pl = 0, 0
        lazy_cl = []
        for k, pr in enumerate(st['provisional']):
            if k not in want:
                continue
            Cb = U.edges_from_json(pr['blocked'])
            if U.nparts(Cb) <= st['full_max']:
                for img in CG.images(Cb, P):
                    clauses.append([-ev(u, v) for u, v in img])
                    pf += 1
            else:
                lazy_cl.append([-ev(u, v) for u, v in Cb])
        for li in st.get('prov_lazy_images', []):
            if li['prov'] not in want:
                continue
            Cb = U.edges_from_json(st['provisional'][li['prov']]['blocked'])
            img = U.apply_relabel(Cb, li['relabel'])
            assert img == U.edges_from_json(li['edges']), 'provisional lazy image mismatch'
            lazy_cl.append([-ev(u, v) for u, v in img])
        sections.append(['prov_full', pf])
        clauses += lazy_cl
        sections.append(['prov_lazy', len(lazy_cl)])
    return clauses, sections, ids


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--proof', action='store_true')
    ap.add_argument('--cross', default='')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'proof'))
    ap.add_argument('--name', default='P5B8_M1')
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates'))
    ap.add_argument('--no-lex', action='store_true')
    ap.add_argument('--with-provisional', default='', help="'all' or comma-separated provisional indices")
    a = ap.parse_args()
    from pysat.solvers import Solver
    st = json.load(open(a.state))
    t0 = time.time()
    prov = None
    if a.with_provisional:
        prov = list(range(len(st['provisional']))) if a.with_provisional == 'all' else \
            [int(x) for x in a.with_provisional.split(',')]
        prov = [k for k in prov if st['provisional'][k].get('superseded_by_exact') is None]
    clauses, sections, ids = build_formula(st, a.cert_dir, lex=not a.no_lex, provisional=prov)
    print(f'{len(st["cores"])} certificates re-checked; formula built in {time.time() - t0:.1f}s', flush=True)
    nv = max(abs(l) for c in clauses for l in c)
    os.makedirs(a.out, exist_ok=True)
    name = a.name + ('_nolex' if a.no_lex else '')
    cnf_path = os.path.join(a.out, f'{name}.cnf.gz')
    with gzip.open(cnf_path, 'wt') as f:
        f.write(f'c PC-1816 track M1: {st["P"]}x{st["B"]} steered-basis model + closure CNF, exact cores only '
                f'({len(st["cores"])} cores, {len(st["lazy_images"])} lazy images)\n')
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    vm = {str(i): o for o, i in ids.obj2id.items() if i <= nv}
    with gzip.open(os.path.join(a.out, f'{name}.varmap.json.gz'), 'wt') as f:
        json.dump(vm, f)
    info = {'state': os.path.relpath(a.state, U.HERE), 'P': st['P'], 'B': st['B'], 'cores': len(st['cores']),
            'lazy_images': len(st['lazy_images']), 'closure': st['closure'], 'full_max': st['full_max'],
            'lex': not a.no_lex, 'provisional_premises': prov, 'vars': nv, 'clauses': len(clauses),
            'sections': sections,
            'cnf': os.path.relpath(cnf_path, U.HERE), 'runs': []}
    with open(os.path.join(a.out, f'{name}.sections.json'), 'w') as f:
        json.dump(sections, f)
    print(json.dumps({k: v for k, v in info.items() if k not in ('runs', 'sections')}), flush=True)

    def run(sname, proof):
        t1 = time.time()
        s = Solver(name=sname, bootstrap_with=clauses, with_proof=proof)
        ok = s.solve()
        rec = {'solver': sname, 'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t1, 1)}
        if proof and ok is False:
            pr = s.get_proof()
            pth = os.path.join(a.out, f'{name}.drat.gz')
            with gzip.open(pth, 'wt') as f:
                for line in pr:
                    f.write(line.strip() + '\n')
            rec['proof'] = os.path.relpath(pth, U.HERE)
            rec['proof_lines'] = len(pr)
        s.delete()
        print(json.dumps(rec), flush=True)
        return rec

    info['runs'].append(run('cadical195', a.proof))
    for sname in [x for x in a.cross.split(',') if x]:
        info['runs'].append(run(sname, False))
    with open(os.path.join(a.out, f'{name}.json'), 'w') as f:
        json.dump(info, f, indent=1)


if __name__ == '__main__':
    main()
