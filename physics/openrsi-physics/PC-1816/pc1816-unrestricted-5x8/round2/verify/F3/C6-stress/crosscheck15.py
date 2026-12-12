"""Cross-check the 15-word set found at the flagged point: every pair (a) primal residual
over MY pair cone, (b) F3's own Cone verdict (generators el[w] & el[s] from F3's
Cone object, SDP), (c) primal residual over F3's generator set.  Any pair that F3's
Cone calls feasible while my LP certifies incompatible is a discrepancy."""
import json, itertools, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairverify as PV
F3 = PV.F3
sys.path.insert(0, os.path.join(F3, 'lib')); sys.path.insert(0, F3)
import fam_common as FC, run_eval as RE, povm_check as PCk, cgpt
import cvxpy as cp
name = 'mubF6_s6:000|001|002|004|010|011'
rec = [json.loads(l) for l in open(F3 + '/data/points2_near.jsonl') if '"point": "D210_t0.10"' in l and name in l][0]
G = np.array([[complex(*z) for z in row] for row in rec['G']]); G = (G + G.conj().T) / 2; G = 3 * G / np.trace(G).real
fc = json.load(open(os.path.join(HERE, 'flagcheck.json')))
S = fc['extra_greedy_set']
specs = {c['name']: c['alice'] for c in json.load(open(F3 + '/data/cfg_mubF6.json'))}
C = FC.Config(FC.distinct_bases(RE.to_alice(specs[name])))
cone = PCk.Cone(C, G)
el = cgpt.elig_table(C, cone)
al = PV.build_from_name(name)
words = list(itertools.product(*[range(3) for _ in al]))
assert words == C.words
def resid_f3(E):
    idx = [g for g in range(len(cone.masks)) if (E >> g) & 1]
    Ls = [g for g in idx if g < cone.nl]; Ps = [g - cone.nl for g in idx if g >= cone.nl]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls: expr = expr + sum(c[q] * np.outer(cone.lines[g], cone.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps): expr = expr + cone.planes[p] @ X @ cone.planes[p].conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), [X >> 0 for X in Xs]); prob.solve(solver=cp.CLARABEL)
    return prob.value, len(Ls), len(Ps)
out = []
disc = 0
for i, j in itertools.combinations(S, 2):
    rw = [al[x][o] for x, o in enumerate(words[i])]; rs = [al[x][o] for x, o in enumerate(words[j])]
    lines, planes = PV.pair_cone(rw, rs)
    st, info = PV.separate(G, lines, planes)
    pst, pres = PV.primal_check(G, lines, planes)
    E = el[i] & el[j]
    f3_feas = bool(E) and cone.feasible(E)
    r3, nl3, np3 = resid_f3(E) if E else (None, 0, 0)
    # my line set vs F3's line set (as rays)
    f3_lines = [cone.lines[g] for g in range(cone.nl) if (E >> g) & 1]
    mine_in_f3 = all(any(PV.same_ray(p, q, 1e-7) for q in f3_lines) for p in lines)
    f3_in_mine = all(any(PV.same_ray(p, q, 1e-7) for q in lines) for p in f3_lines) if f3_lines else True
    if f3_feas and st == 'certified':
        disc += 1
    out.append({'pair': [i, j], 'mine': st, 'cert_margin': info.get('certified_trZpG') if info else None, 'my_primal_resid': pres,
                'f3_cone_feasible': f3_feas, 'f3_primal_resid': r3, 'n_lines_mine': len(lines), 'n_lines_f3': nl3, 'n_planes_mine': len(planes), 'n_planes_f3': np3,
                'same_line_sets': mine_in_f3 and f3_in_mine})
print('pairs', len(out), 'certified (mine)', sum(o['mine'] == 'certified' for o in out), 'F3 Cone says feasible', sum(o['f3_cone_feasible'] for o in out), 'discrepancies', disc)
print('line sets identical for all pairs:', all(o['same_line_sets'] for o in out), ' plane counts equal:', all(o['n_planes_mine'] == o['n_planes_f3'] for o in out))
print('min primal residual (mine, F3 generators):', min(o['my_primal_resid'] for o in out), min(o['f3_primal_resid'] for o in out if o['f3_primal_resid'] is not None))
json.dump(out, open(os.path.join(HERE, 'crosscheck15.json'), 'w'), indent=1)
