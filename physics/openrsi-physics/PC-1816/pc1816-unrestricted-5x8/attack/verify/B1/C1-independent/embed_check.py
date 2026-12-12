import json, itertools, sys
sys.path.insert(0, '.')
from indep_sat import images
P4 = json.load(open('../../../../nonmax/results/cegar_P4B11_state.json'))['cores']
X4 = json.load(open('../../../exact/certify/exact_cegar_X4_state.json'))['cores']
T = lambda e: frozenset((tuple(e[0]), tuple(e[1])))
x1 = {T(e) for e in X4[1]}
x0 = {T(e) for e in X4[0]}
cert1 = json.load(open('../../../exact/certify/certificates/X4_core001.json'))
used = {frozenset((tuple(f['a']), tuple(f['b']))) for f in cert1['facts'] if f['rule'] == 'edge'}
print('X4_core001 size', len(x1), 'cert uses', len(used), sorted(tuple(sorted(e)) for e in used))
for k, C in enumerate(P4):
    Cs = [(tuple(e[0]), tuple(e[1])) for e in C]
    imgs = images(Cs, 4)
    in1 = any(img <= x1 for img in imgs)
    in0 = any(img <= x0 for img in imgs)
    usedimg = any(img == used for img in imgs)
    sub_used = any(img <= used for img in imgs)
    if in1 or in0 or usedimg or sub_used:
        print(f'core {k} ({len(C)} edges): image inside X4_core001={in1}, inside X4_core000={in0}, equals cert-used-7={usedimg}, inside used-7={sub_used}')
print('core16 size', len(P4[16]), P4[16])
# is X4_core000 (11 edges) an image-superset of any saved core?
