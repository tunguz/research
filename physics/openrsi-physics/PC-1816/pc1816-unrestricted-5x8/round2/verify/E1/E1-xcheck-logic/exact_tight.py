"""Exact check (standard library) that each of the 18 H_w in cert_W.json is
traceless and PSD on the six planes a^perp of its word w (2x2 compressions
B^dag H B, B = [(a0,-a1,0), (a0,0,-a2)] spanning a^perp since |a_i| = 1;
PSD iff both diagonal entries >= 0 and det >= 0).  Then every line hitting w
lies in one of these planes, so Tr(H_w G) >= 0 on C({w}): G = I is on the
boundary of C({w}) and G = I - eps H_w/||H_w|| is outside for every eps > 0
(used by boundary_probe.py)."""
import json
from fractions import Fraction as Fr
import exact_member as EM

TR = EM.TR
res = json.load(open(TR + '/results.json'))
bases = res['configuration']['bases_sixth_root_exponents']
cw = json.load(open(TR + '/cert_W.json'))
assert cw['bases'] == bases
rays = [[tuple(EM.ZETA[k] for k in r) for r in B] for B in bases]
Z = (Fr(0), Fr(0))
def Hmat(h):
    h = [Fr(t) for t in h]
    H = [[Z] * 3 for _ in range(3)]
    H[0][0], H[1][1], H[2][2] = (h[0], Fr(0)), (h[1], Fr(0)), (h[2], Fr(0))
    H[0][1], H[0][2], H[1][2] = (h[3], h[4]), (h[5], h[6]), (h[7], h[8])
    for i, j in ((0, 1), (0, 2), (1, 2)):
        H[j][i] = EM.conj(H[i][j])
    return H
def quad(u, H, v):   # u^dag H v
    s = Z
    for i in range(3):
        for j in range(3):
            s = EM.add(s, EM.mul(EM.mul(EM.conj(u[i]), H[i][j]), v[j]))
    return s
neg = lambda x: (-x[0], -x[1])
out = {'n': 0, 'traceless': 0, 'psd_on_all_six_planes': 0, 'zero_det_planes': 0, 'fail': []}
for item in cw['tight']:
    w = item['word']; H = Hmat(item['H'])
    out['n'] += 1
    tr = EM.add(EM.add(H[0][0], H[1][1]), H[2][2])
    out['traceless'] += (tr == Z)
    ok = True
    for x, o in enumerate(w):
        a = rays[x][o]
        u1 = (a[0], neg(a[1]), Z); u2 = (a[0], Z, neg(a[2]))
        k11, k22, k12 = quad(u1, H, u1), quad(u2, H, u2), quad(u1, H, u2)
        assert k11[1] == 0 and k22[1] == 0
        det = k11[0] * k22[0] - EM.mul(k12, EM.conj(k12))[0]
        if not (k11[0] >= 0 and k22[0] >= 0 and det >= 0):
            ok = False
        out['zero_det_planes'] += (det == 0)
    out['psd_on_all_six_planes'] += ok
    if not ok or tr != Z:
        out['fail'].append(w)
out['verdict'] = 'PASS' if (out['traceless'] == out['psd_on_all_six_planes'] == out['n'] == 18) else 'FAIL'
print(json.dumps(out)); json.dump(out, open('exact_tight.json', 'w'), indent=1)
