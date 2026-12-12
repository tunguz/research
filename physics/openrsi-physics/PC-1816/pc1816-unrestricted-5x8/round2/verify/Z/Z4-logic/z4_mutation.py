#!/usr/bin/env python3
"""Mutation tests: does phasecopy/verify_certs.py (imported read-only, no
bytecode written) reject corrupted pairsI certificates?  Mutants are written
to ./mutants/.  Also cross-checks each mutated pair with z4_check.check_pairI."""
import copy, importlib.util, json, os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from z4_check import PC, E, Fr, build, parse_mat, check_pairI, cross, quad
spec = importlib.util.spec_from_file_location('vc', os.path.join(PC, 'verify_certs.py'))
vc = importlib.util.module_from_spec(spec); spec.loader.exec_module(vc)
seeds = json.load(open(vc.SEEDS))

def enc(H):
    def s(x): return str(x)
    return [[[s(z.p), s(z.q)] for z in row] for row in H]

def run(name, cert):
    p = os.path.join(HERE, 'mutants', name + '.json')
    json.dump(cert, open(p, 'w'))
    try:
        kind, ok, what = vc.verify_file(p, seeds)
    except (AssertionError, KeyError) as e:
        kind, ok, what = '?', False, 'error %r' % e
    return ok, what

res = {}
for base in ('pairsI_target.json', 'pairsI_c001.json', 'pairsI_c151.json'):
    C = json.load(open(os.path.join(PC, 'certs', base)))
    cols = [[E(Fr(p), Fr(q)) for p, q in col] for col in C['seed_columns_Zomega']]
    B = build(cols, *C['gen'])
    out = {}
    out['original'] = run(base[:-5] + '_orig', C)
    c = copy.deepcopy(C); c['pairs'][0]['H_pair'] = enc([[-z for z in row] for row in parse_mat(C['pairs'][0]['H_pair'])])
    out['negate_H'] = run(base[:-5] + '_neg', c)
    c = copy.deepcopy(C); c['words'][1] = c['words'][0]
    out['duplicate_word'] = run(base[:-5] + '_dup', c)
    c = copy.deepcopy(C); c['pairs'] = c['pairs'][1:]
    out['drop_pair'] = run(base[:-5] + '_drop', c)
    c = copy.deepcopy(C); c['gen'] = [1, 2] if C['gen'] != [1, 2] else [1, 3]
    out['other_generator'] = run(base[:-5] + '_gen', c)
    c = copy.deepcopy(C); c['m'] = C['m'] - 1
    out['wrong_m'] = run(base[:-5] + '_m', c)
    # line-violation mutant: H' = H - t v v^dag, v the line generator with smallest value
    pr = C['pairs'][0]
    H = parse_mat(pr['H_pair'])
    w1, w2 = pr['pair']
    best = None
    for x, o in enumerate(w1):
        for y, o2 in enumerate(w2):
            a, b = B[x][o], B[y][o2]
            cr = cross(a, b)
            if any(t.nz() for t in cr):
                v = [t.cj() for t in cr]
                val = quad(H, v).re()
                nv = sum((t * t.cj()).re() for t in v)
                if best is None or val / nv ** 2 < best[0]:
                    best = (val / nv ** 2, v, val, nv)
    if best is not None:
        _, v, val, nv = best
        t = (val + 1) / nv ** 2  # v^dag H' v = val - t nv^2 = -1 < 0
        Hp = [[H[i][j] - E(t) * v[i] * v[j].cj() for j in range(3)] for i in range(3)]
        c = copy.deepcopy(C); c['pairs'][0]['H_pair'] = enc(Hp)
        out['line_violation'] = run(base[:-5] + '_line', c)
        out['line_violation_indep'] = check_pairI(B, w1, w2, Hp)[0]
    res[base] = out
    print(base, json.dumps(out, default=str))
json.dump(res, open(os.path.join(HERE, 'z4_mutation.json'), 'w'), indent=1, default=str)
