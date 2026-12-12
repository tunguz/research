import json, sys
sys.path.insert(0, '.')
from indep_sat import images
P4 = json.load(open('../../../../nonmax/results/cegar_P4B11_state.json'))['cores']
cert1 = json.load(open('../../../exact/certify/certificates/X4_core001.json'))
used = [(tuple(f['a']), tuple(f['b'])) for f in cert1['facts'] if f['rule'] == 'edge']
imgs = images(used, 4)
T = lambda e: frozenset((tuple(e[0]), tuple(e[1])))
for k, C in enumerate(P4):
    Cs = {T(e) for e in C}
    if any(img <= Cs for img in imgs):
        print('used-7 set of X4_core001 embeds into saved core', k, len(C))
print('done; images of used-7:', len(imgs))
