"""Exact single-word excluding POVMs at G = I for the 18 tight words of the
orbit of (0,0,0,1,0,0), which special lines alone cannot decompose.
The tight dual H0 of w0 = (0,0,0,1,0,0) (exact, Tr 0, PSD on its planes) is
mapped to the other words of the orbit by the explicit monomial symmetries
(exact in Q(sqrt(-3))); any excluding decomposition of I must live on the
kernels of the plane compressions of H_w, which supplies exact plane vectors.
Then LP (HiGHS) + exact support solve.  Appends to cert_member.json."""
import itertools, json, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import core
import verify_e1 as V
from make_cert_I import BASES
from make_cert_member import outer_vec, solve_exact

eng = core.Engine()
C = eng.C
cfg = V.build(BASES)
gens, words, rays = cfg['gens'], cfg['words'], cfg['rays']
widx = {w: i for i, w in enumerate(words)}

# --- explicit symmetries (P, a, b, cj) with their word permutations (as in cg_sym) ---
z = [np.exp(2j * np.pi * k / 6) for k in range(6)]
def ray_index(v):
    for s, r in enumerate(C.rays):
        if abs(abs(np.vdot(r, v)) - 1) < 1e-8:
            return s
    return None
syms = []
for P in itertools.permutations(range(3)):
    Pm = np.eye(3)[list(P)]
    for a in range(6):
        for b in range(6):
            U = Pm @ np.diag([1, z[a], z[b]])
            for cj in (False, True):
                img = []
                ok = True
                for s, r in enumerate(C.rays):
                    t = ray_index(U @ (np.conj(r) if cj else r))
                    if t is None:
                        ok = False; break
                    img.append(t)
                if not ok:
                    continue
                xmap = {}
                for s, t in enumerate(img):
                    if xmap.setdefault(C.slot[s][0], C.slot[t][0]) != C.slot[t][0]:
                        ok = False; break
                if not ok or len(set(xmap.values())) != C.m:
                    continue
                def wmap(w, img=img):
                    w2 = [None] * C.m
                    for x, o in enumerate(w):
                        x2, o2 = C.slot[img[3 * x + o]]
                        w2[x2] = o2
                    return tuple(w2)
                syms.append((P, a, b, cj, wmap))
print('explicit symmetries found:', len(syms))

# --- exact arithmetic with Fractions in pairs (p + q sqrt(-3)) ---
ZF = [(Fr(1), Fr(0)), (Fr(1, 2), Fr(1, 2)), (Fr(-1, 2), Fr(1, 2)), (Fr(-1), Fr(0)), (Fr(-1, 2), Fr(-1, 2)), (Fr(1, 2), Fr(-1, 2))]
def fmul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def image_H(h, P, a, b, cj):
    H = V.hermitian(h)
    H = [[(Fr(e[0]), Fr(e[1])) for e in row] for row in H]
    if cj:
        H = [[(e[0], -e[1]) for e in row] for row in H]
    d = [0, a, b]
    M = [[fmul(ZF[(d[i] - d[j]) % 6], H[i][j]) for j in range(3)] for i in range(3)]
    R = [[M[P[i]][P[j]] for j in range(3)] for i in range(3)]
    # back to integer data [h00,h11,h22,x01,y01,x02,y02,x12,y12] (scale by 2 if needed)
    vals = [R[0][0][0], R[1][1][0], R[2][2][0], R[0][1][0], R[0][1][1], R[0][2][0], R[0][2][1], R[1][2][0], R[1][2][1]]
    assert all(R[i][i][1] == 0 for i in range(3))
    den = 1
    for v in vals:
        den = den * v.denominator // np.gcd(den, v.denominator)
    return [int(v * den) for v in vals]

H0 = [-4, -4, 8, -7, 5, -1, 5, -7, 3]
w0 = (0, 0, 0, 1, 0, 0)
orbit = sorted(set(s[4](w0) for s in syms))
print('orbit of w0 under explicit symmetries:', len(orbit))
duals = {}
for (P, a, b, cj, wmap) in syms:
    w = wmap(w0)
    if w in duals:
        continue
    h = image_H(H0, P, a, b, cj)
    assert sum(h[:3]) == 0
    duals[w] = h

def plane_B(a):
    e = [((2, 0), V.ZERO, V.ZERO), (V.ZERO, (2, 0), V.ZERO), (V.ZERO, V.ZERO, (2, 0))]
    cands = [V.vconj(V.cross(a, ek)) for ek in e]
    cands = [c for c in cands if V.is_nonzero_vec(c)]
    return next([c1, c2] for c1, c2 in itertools.combinations(cands, 2) if not V.parallel(c1, c2))

lines = [(g[1][0], g[2]) for g in gens if g[0] == 'line']
bI = [1, 1, 1, 0, 0, 0, 0, 0, 0]
cert = json.load(open('cert_member.json'))
have = set(tuple(x['word']) for x in cert['words'])
added = 0
for w in orbit:
    if w in have:
        continue
    h = duals[w]
    H = V.hermitian(h)
    extra = []
    for x, o in enumerate(w):
        a = rays[3 * x + o]
        B = plane_B(a)
        assert V.psd_on_plane(H, B), 'image dual not PSD on plane'
        k11 = V.quad(H, B[0], B[0]); k22 = V.quad(H, B[1], B[1]); k12 = V.quad(H, B[0], B[1])
        det = k11[0] * k22[0] - (k12[0] ** 2 + 3 * k12[1] ** 2)
        if k11[0] == 0 and k22[0] == 0:
            extra += [B[0], B[1]]                      # compression zero: whole plane allowed
        elif det == 0:
            # kernel of [[k11,k12],[conj k12,k22]]: (k12, -k11) if k11 != 0 else (k22, -conj k12)
            if k11[0] != 0:
                c1, c2 = k12, (-k11[0], 0)
            else:
                c1, c2 = (k22[0], 0), (-V.cj(k12)[0], -V.cj(k12)[1])
            u = tuple(V.add(V.mul(c1, B[0][i]), V.mul(c2, B[1][i])) for i in range(3))
            assert V.is_zero(V.vdot(u, a))
            extra.append(u)
    widx_w = widx[w]
    cand = [v for v, msk in lines if (msk >> widx_w) & 1] + extra
    A = np.array([outer_vec(v) for v in cand], dtype=float).T
    rng = np.random.default_rng(5)
    sol = None
    for attempt in range(8):
        cost = rng.random(len(cand)) if attempt else np.ones(len(cand))
        res = linprog(cost, A_eq=A, b_eq=np.array(bI, float), bounds=(0, None), method='highs-ds')
        if res.status != 0:
            print('  LP status', res.status, 'for', w)
            break
        supp = [k for k in range(len(cand)) if res.x[k] > 1e-9]
        Ae = [[outer_vec(cand[k])[r] for k in supp] for r in range(9)]
        xs = solve_exact(Ae, bI)
        if xs is not None and all(t > 0 for t in xs):
            sol = [(cand[k], xs[i]) for i, k in enumerate(supp)]
            break
    if sol is None:
        print('word', w, 'still no exact decomposition (extra plane vectors %d)' % len(extra))
        continue
    cert['words'].append({'word': list(w), 'terms': [[[list(c) for c in v], str(cf)] for v, cf in sol]})
    added += 1
print('added', added, 'total words', len(cert['words']))
json.dump(cert, open('cert_member.json', 'w'))
