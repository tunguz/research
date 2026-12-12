#!/usr/bin/env python3
"""Replacement controls for the three track-M1 mutations that turned out to be VALID clauses:
genuinely unsound variants of the chain, perp and eigR mutations, run through check_closure_cnf.py.
  chain3  : a chain clause on three DIFFERENT settings with the conclusion exponent shifted by +1
            (a ~ K^(k+l) c and a ~ K^(k+l+1) c force c to be an eigenvector: unsound for generic c)
  perpX   : a perp clause with a, d in different settings, conclusion exponent shifted by +1 (unsound
            for the same reason)
  eigR3   : the first eigR clause on a cross-setting pair with its E premise moved to a vertex of a
            THIRD setting (no constraint on the pair at all: unsound)
Each mutated clause is also tested for RUP against the unmutated closure clauses (must fail).
"""
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rerun_controls as RC  # noqa: E402


def main():
    os.makedirs(RC.TMP, exist_ok=True)
    clauses, sections = RC.read(RC.SRC)
    import gzip
    vm = {int(k): v for k, v in json.load(gzip.open(RC.SRC + '.varmap.json.gz', 'rt')).items()}
    inv = {json.dumps(o): i for i, o in vm.items()}
    closure = []
    pos = 0
    for s, n in sections:
        if s.startswith('closure:'):
            closure += clauses[pos:pos + n]
        pos += n
    res = {}
    picks = {}
    # chain on three different settings
    a, b = RC.section_range(sections, 'closure:chain')
    for idx in range(a, b):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        verts = {tuple(v) for o in objs for v in o[1:3]}
        if len({v[0] for v in verts}) == 3:
            p = [t for t, l in enumerate(c) if l > 0][0]
            o2 = list(vm[abs(c[p])])
            o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
            if json.dumps(o2) in inv:
                new = list(c)
                new[p] = inv[json.dumps(o2)]
                picks['chain3'] = (idx, new)
                break
    # perp with a, d in different settings, cross pair (b, c) carrying an I literal
    a, b = RC.section_range(sections, 'closure:perp')
    for idx in range(a, b):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        hs = [o for o in objs if o[0] == 'H']
        posl = [t for t, l in enumerate(c) if l > 0][0]
        concl = vm[abs(c[posl])]
        if concl[0] == 'P' and hs[0][1][0] != hs[1][1][0] and any(o[0] == 'I' for o in objs):
            o2 = list(concl)
            o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
            if json.dumps(o2) in inv:
                new = list(c)
                new[posl] = inv[json.dumps(o2)]
                picks['perpX'] = (idx, new)
                break
    # eigR on a cross-setting pair, E moved to a third setting
    a, b = RC.section_range(sections, 'closure:eigR')
    for idx in range(a, b):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        R = [o for o in objs if o[0] in ('R', 'e')][0]
        if R[1][0] != R[2][0]:
            used = {R[1][0], R[2][0]}
            x = [s for s in range(4) if s not in used][0]
            new = [(-inv[json.dumps(['E', [x, 0]])] if vm[abs(l)][0] == 'E' else l) for l in c]
            picks['eigR3'] = (idx, new)
            break
    from pysat.solvers import Solver
    with Solver(name='minisat22', bootstrap_with=closure) as s:
        for tag, (idx, new) in picks.items():
            cl = [list(c) for c in clauses]
            orig = cl[idx]
            cl[idx] = new
            name = os.path.join(RC.TMP, 'extra_' + tag)
            RC.write(name, cl, sections)
            r = RC.run([RC.PY, os.path.join(RC.SRCDIR, 'check_closure_cnf.py'), name, '--no-distinct'],
                       'closurecheck_extra_' + tag)
            st, _ = s.propagate(assumptions=[-l for l in new])
            res[tag] = {'index': idx,
                        'original': [('+' if l > 0 else '-', vm[abs(l)]) for l in orig],
                        'mutated': [('+' if l > 0 else '-', vm[abs(l)]) for l in new],
                        'rejected': r.returncode != 0,
                        'last_line': (r.stdout.strip().splitlines() or [''])[-1][:300],
                        'RUP_wrt_unmutated_closure': st is False}
    json.dump(res, open(os.path.join(RC.OUT, 'extra_unsound_controls.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
