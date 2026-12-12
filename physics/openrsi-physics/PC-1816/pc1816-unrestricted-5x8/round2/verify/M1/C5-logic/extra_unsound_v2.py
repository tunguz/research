#!/usr/bin/env python3
"""Second batch of replacement controls (no coincident rays needed): chain on 3 settings with k, l, k+l != 0,
perp with a, d, b, c in 4 distinct settings and p-m != 0, eigR with E moved to a third setting; each run
through check_closure_cnf.py AND given an exact rational witness (K = diag(1,2,3)) that the mutated clause
is violated in a realization with pairwise distinct rays (so it is unsound in either semantics)."""
import gzip, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rerun_controls as RC
import semantic_mutants as SM


def facts_value(o, X):
    k = o[0]
    t = lambda v: tuple(v)
    if k == 'e':
        return SM.R(X[t(o[1])], X[t(o[2])], 0)
    if k == 'R':
        return SM.R(X[t(o[1])], X[t(o[2])], o[3])
    if k == 'P':
        return SM.P(X[t(o[1])], X[t(o[2])], o[3])
    if k == 'E':
        return SM.E(X[t(o[1])])
    if k == 'H':
        a, m, b, c, j = t(o[1]), o[2], t(o[3]), t(o[4]), o[5]
        return SM.R(X[a], X[b], m) and SM.R(X[a], X[c], m + j)
    if k == 'I':
        return any(SM.R(X[t(o[1])], X[t(o[2])], r) for r in range(-12, 13))
    raise ValueError(o)


def main():
    clauses, sections = RC.read(RC.SRC)
    vm = {int(k): v for k, v in json.load(gzip.open(RC.SRC + '.varmap.json.gz', 'rt')).items()}
    inv = {json.dumps(o): i for i, o in vm.items()}
    one = [F(1), F(1), F(1)]
    picks = {}
    a0, b0 = RC.section_range(sections, 'closure:chain')
    for idx in range(a0, b0):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        verts = {tuple(v) for o in objs for v in o[1:3]}
        neg = [o for o, l in zip(objs, c) if l < 0]
        if len({v[0] for v in verts}) == 3 and all(o[3] != 0 for o in objs):
            p = [t for t, l in enumerate(c) if l > 0][0]
            o2 = list(vm[abs(c[p])]); o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
            if o2[3] == 0 or json.dumps(o2) not in inv:
                continue
            new = list(c); new[p] = inv[json.dumps(o2)]
            # witness: propagate x ~ K^n y from one free vertex
            X = {}
            v0 = sorted(verts)[0]; X[v0] = one
            for _ in range(3):
                for o in neg:
                    x, y, n = tuple(o[1]), tuple(o[2]), o[3]
                    if y in X and x not in X: X[x] = SM.Kp(X[y], n)
                    if x in X and y not in X: X[y] = SM.Kp(X[x], -n)
            picks['chain3'] = (idx, new, X)
            break
    a0, b0 = RC.section_range(sections, 'closure:perp')
    for idx in range(a0, b0):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        hs = [o for o in objs if o[0] == 'H']
        pl = [t for t, l in enumerate(c) if l > 0][0]
        concl = vm[abs(c[pl])]
        if concl[0] != 'P' or concl[3] == 0:
            continue
        (aa, m, bb, cc, j), (dd, p, _, _, _) = [tuple(map(lambda z: tuple(z) if isinstance(z, list) else z, h[1:])) for h in hs]
        if len({aa[0], dd[0], bb[0], cc[0]}) != 4:
            continue
        o2 = list(concl); o2[3] = o2[3] + 1 if abs(o2[3] + 1) <= 3 else o2[3] - 1
        if json.dumps(o2) not in inv:
            continue
        new = list(c); new[pl] = inv[json.dumps(o2)]
        b = one; cv = [F(1), F(-2), F(1)]                      # b^T c = 0 -> I(b,c) true
        w = SM.cross(b, SM.Kp(cv, j))
        X = {bb: b, cc: cv, aa: SM.Kp(w, -m), dd: SM.Kp(w, -p)}
        picks['perpX4'] = (idx, new, X)
        break
    a0, b0 = RC.section_range(sections, 'closure:eigR')
    for idx in range(a0, b0):
        c = clauses[idx]
        objs = [vm[abs(l)] for l in c]
        Rr = [o for o in objs if o[0] in ('R', 'e')]
        if Rr[0][1][0] != Rr[0][2][0] and Rr[0][3] == -3 and Rr[1][3] == -2:
            used = {Rr[0][1][0], Rr[0][2][0]}
            x = [s for s in range(4) if s not in used][0]
            new = [(-inv[json.dumps(['E', [x, 0]])] if vm[abs(l)][0] == 'E' else l) for l in c]
            X = {tuple(Rr[0][1]): one, tuple(Rr[0][2]): [F(13), F(-128), F(81)], (x, 0): [F(1), F(0), F(0)]}
            picks['eigR3'] = (idx, new, X)
            break
    res = {}
    for tag, (idx, new, X) in picks.items():
        cl = [list(c) for c in clauses]; orig = cl[idx]; cl[idx] = new
        name = os.path.join(RC.TMP, 'extra2_' + tag)
        RC.write(name, cl, sections)
        r = RC.run([RC.PY, os.path.join(RC.SRCDIR, 'check_closure_cnf.py'), name, '--no-distinct'], 'closurecheck_extra2_' + tag)
        vals = [(l > 0, facts_value(vm[abs(l)], X)) for l in new]
        violated = all((v is False) if s else (v is True) for s, v in vals)
        vs = list(X.values())
        distinct = all(not SM.par(vs[i], vs[k]) for i in range(len(vs)) for k in range(i + 1, len(vs)))
        res[tag] = {'index': idx, 'original': [('+' if l > 0 else '-', vm[abs(l)]) for l in orig],
                    'mutated': [('+' if l > 0 else '-', vm[abs(l)]) for l in new],
                    'rejected_by_checker': r.returncode != 0, 'last_line': (r.stdout.strip().splitlines() or [''])[-1][:200],
                    'exact_witness_violates_mutated_clause': violated, 'witness_rays_pairwise_distinct': distinct,
                    'witness': {str(k): [str(t) for t in v] for k, v in X.items()},
                    'note': 'each witness vector lies in its own setting (distinct settings), so it extends to a '
                            'K-orthonormal basis of that setting; K = diag(1,2,3)'}
    json.dump(res, open(os.path.join(RC.OUT, 'extra_unsound_v2.json'), 'w'), indent=1)
    for k, v in res.items():
        print(k, v['mutated'], v['rejected_by_checker'], v['exact_witness_violates_mutated_clause'], v['witness_rays_pairwise_distinct'])


if __name__ == '__main__':
    main()
