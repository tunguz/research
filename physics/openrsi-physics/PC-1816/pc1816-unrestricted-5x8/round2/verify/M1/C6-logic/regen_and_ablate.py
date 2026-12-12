#!/usr/bin/env python3
"""C6 verifier: (a) regenerate the proved CNFs from the M1 code and compare them literally (clause order,
ids) and compare the stored variable maps with the regenerating pool; (b) re-run the ablation for
P=4, B=174 and check every SAT model against every clause of the ablated formula, and produce and
check (with my own compiled copy of drup_check.c) a DRAT proof for every UNSAT ablation.
Writes only into this folder."""
import gzip
import json
import os
import subprocess
import sys
import time

OUT = os.path.dirname(os.path.abspath(__file__))
E = os.path.abspath(os.path.join(OUT, '..', '..', '..', 'steered', 'exact5x8'))
sys.path.insert(0, E)
import m1util as U  # noqa: E402  (adds nonmax, certify to sys.path)


def read_cnf(path):
    cls = []
    with gzip.open(path, 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    cls.append(cur)
                    cur = []
                else:
                    cur.append(x)
    return cls


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def regen(name, state):
    import final_check as FC
    st = json.load(open(os.path.join(E, state)))
    clauses, sections, ids = FC.build_formula(st, os.path.join(E, 'certificates'), check=True, lex=True)
    stored = read_cnf(os.path.join(E, 'proof', name + '.cnf.gz'))
    same_clauses = [list(c) for c in clauses] == stored
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(os.path.join(E, 'proof', name + '.varmap.json.gz'), 'rt')).items()}
    nv = max(abs(l) for c in clauses for l in c)
    pool_map = {i: vt(o) if isinstance(o, list) else o for o, i in ids.obj2id.items() if i <= nv}
    same_vm = pool_map == vm
    secs = json.load(open(os.path.join(E, 'proof', name + '.sections.json')))
    same_secs = [list(s) for s in sections] == [list(s) for s in secs]
    return {'name': name, 'regenerated_clauses_identical': same_clauses, 'n_clauses': len(stored),
            'varmap_identical_to_pool': same_vm, 'sections_identical': same_secs}


def ablation(P=4, B=174):
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import closure_enc as CE
    groups = {'perp (hdef+perp+ind)': ('hdef', 'perp', 'ind'), 'pole': ('pole',), 'trans': ('trans',),
              'chain (+chaineig)': ('chain', 'chaineig'), 'eigen (eigR+eigP)': ('eigR', 'eigP'),
              'chain only (chaineig kept)': ('chain',), 'chaineig only': ('chaineig',),
              'pos': ('pos',), 'set': ('set',), 'none removed': ()}
    res = {}
    for gname, drop in groups.items():
        cnf, ids, V, cross = GS.build(P, B, None, True, False)

        def ev(u, v):
            u, v = CG.canon((tuple(u), tuple(v)))
            return ids.id(('e', u, v))
        cl = [list(c) for c in cnf.clauses] + symbreak.clauses(P, ev, ids)
        for k, v in CE.Enc(P, ev, ids, 3, 2, 2, distinct=False).clauses().items():
            if k not in drop:
                cl += v
        t = time.time()
        s = Solver(name='cadical195', bootstrap_with=cl, with_proof=True)
        ok = s.solve()
        rec = {'dropped': list(drop), 'clauses': len(cl), 'result': 'SAT' if ok else 'UNSAT',
               'solve_seconds': round(time.time() - t, 1)}
        if ok:
            m = s.get_model()
            ms = set(m)
            bad = sum(1 for c in cl if not any(l in ms for l in c))
            rec['model_checked_all_clauses'] = (bad == 0)
            rec['violated_clauses'] = bad
            # how many edges does the model use
            rec['edges_true'] = sum(1 for (u, v) in cross if ids.id(('e', min(u, v), max(u, v))) in ms)
        else:
            tag = 'abl_P%dB%d_%s' % (P, B, '_'.join(drop) if drop else 'none')
            cpath = os.path.join(OUT, tag + '.cnf.gz')
            ppath = os.path.join(OUT, tag + '.drat.gz')
            nv = max(abs(l) for c in cl for l in c)
            with gzip.open(cpath, 'wt') as f:
                f.write('p cnf %d %d\n' % (nv, len(cl)))
                for c in cl:
                    f.write(' '.join(map(str, c)) + ' 0\n')
            with gzip.open(ppath, 'wt') as f:
                for line in s.get_proof():
                    f.write(line.strip() + '\n')
            r = subprocess.run([os.path.join(OUT, 'drup_check_mine'), cpath, ppath], capture_output=True, text=True)
            rec['drup_check'] = r.stdout.strip().splitlines()[-2:]
            os.remove(ppath)   # bulky; the verdict is logged
        s.delete()
        res[gname] = rec
        print(gname, json.dumps(rec), flush=True)
    return res


if __name__ == '__main__':
    out = {'regen': [], 'ablation_P4B174': None}
    for name, state in [('P4B11_M1', 'runs/p4b11/state.json'), ('P4Ball_M1', 'runs/p4all/state.json'),
                        ('P3Ball_M1', 'runs/p3all/state.json')]:
        r = regen(name, state)
        print(json.dumps(r), flush=True)
        out['regen'].append(r)
    out['ablation_P4B174'] = ablation(4, 174)
    json.dump(out, open(os.path.join(OUT, 'regen_and_ablate.json'), 'w'), indent=1)
    print('done')
