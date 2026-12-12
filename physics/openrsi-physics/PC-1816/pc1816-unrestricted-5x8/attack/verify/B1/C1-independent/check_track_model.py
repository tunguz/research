"""Check the track's 25-core SAT model (logs/sat_P4B11_certified.json) with my own semantics (indep_sat.check_model),
against all images of the 25 certified saved cores; also report whether it contains images of the X4 sets."""
import json, sys
sys.path.insert(0, '.')
import indep_sat as S
d = json.load(open('../../../exact/certify/logs/sat_P4B11_certified.json'))
edges = [(tuple(e[0]), tuple(e[1])) for e in d['model_edges']]
groups = [[tuple(u) for u in g] for g in d['model_groups']]
nm = json.load(open('../../../../nonmax/results/cegar_P4B11_state.json'))['cores']
x4 = json.load(open('../../../exact/certify/exact_cegar_X4_state.json'))['cores']
CERT = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,23,24,25,26,27]
blk = set()
for k in CERT:
    blk |= S.images([(tuple(e[0]), tuple(e[1])) for e in nm[k]], 4)
print('track 25-core model:', len(edges), 'edges', len(groups), 'groups; problems:', S.check_model(edges, groups, 4, blk))
es = {frozenset(e) for e in edges}
for j, C in enumerate(x4):
    print(f'contains image of X4_core{j:03d}:', any(img <= es for img in S.images([(tuple(e[0]), tuple(e[1])) for e in C], 4)))
for k in (16, 21, 22):
    print(f'contains image of uncertified core {k}:', any(img <= es for img in S.images([(tuple(e[0]), tuple(e[1])) for e in nm[k]], 4)))
