"""Write MY OWN encoding (indep_sat.py, sb=rev, own sequential counter) of the 4x11 model with the 25 certified
saved cores + 2 X4 sets blocked to DIMACS, solve with CaDiCaL 1.9.5 (pysat) with proof logging, save the proof
for checking with drup_check (own checker)."""
import json, sys, time
sys.path.insert(0, '.')
import indep_sat as S
from pysat.solvers import Solver
out_cnf, out_proof = sys.argv[1], sys.argv[2]
NM = '../../../../nonmax/results/cegar_P4B11_state.json'
X4 = '../../../exact/certify/exact_cegar_X4_state.json'
CERT = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,23,24,25,26,27]
pool = S.Pool()
cls, V, cross, G1, G2, G3, Sv, n_c4 = S.build_clean(4, 11, pool, 'seq')
sbc, ng = S.symbreak(4, pool, cross, 'rev')
cls += sbc
nm = json.load(open(NM))['cores']; x4 = json.load(open(X4))['cores']
sets = [nm[k] for k in CERT] + x4
blocked = set()
for C in sets:
    blocked |= S.images([(tuple(e[0]), tuple(e[1])) for e in C], 4)
E = lambda u, v: pool.v(S.key_edge(u, v))
nb = len(cls)
for img in sorted(blocked, key=lambda s: sorted(s)):
    cls.append([-E(*tuple(e)) for e in img])
with open(out_cnf, 'w') as f:
    f.write(f'p cnf {pool.top} {len(cls)}\n')
    for c in cls:
        f.write(' '.join(map(str, c)) + ' 0\n')
t0 = time.time()
s = Solver(name='cadical195', with_proof=True, bootstrap_with=cls)
ok = s.solve()
print(json.dumps({'vars': pool.top, 'clauses': len(cls), 'blocking': len(blocked), 'result': 'SAT' if ok else 'UNSAT', 'solve_s': round(time.time()-t0, 1)}))
if not ok:
    with open(out_proof, 'w') as f:
        for line in s.get_proof():
            f.write(line.strip() + '\n')
