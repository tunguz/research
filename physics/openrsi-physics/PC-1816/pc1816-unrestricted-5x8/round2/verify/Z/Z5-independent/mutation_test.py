"""Mutation tests: the independent checker must reject corrupted certificates."""
import json, copy, sys, time
from fractions import Fraction as Fr
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/Z/Z5-independent')
import zcheck as Z

path = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs/pointsG_c000.json'
cert = json.load(open(path))
cols, bases = Z.build_config(cert)
P = [p for p in cert['points'] if p['label'] == 'dir0+'][0]
Gi, _ = Z.to_int_matrix(Z.parse_matrix(P['G']))
c = P['pairs'][0]
Hi, L = Z.to_int_matrix(Z.parse_matrix(c['H_pair']))
t0 = time.time()
print('original:', Z.check_pair(bases, c['pair'][0], c['pair'][1], Hi, Gi), 'time %.4f' % (time.time() - t0))
# detail: line values
w1, w2 = c['pair']
R1 = [bases[x][o] for x, o in enumerate(w1)]
R2 = [bases[x][o] for x, o in enumerate(w2)]
vals = []
for a in R1:
    for b in R2:
        if not Z.same_ray(a, b):
            v = Z.vconj(Z.vcross(a, b))
            vals.append(Z.real_of(Z.qform(Hi, v, v)) / L)
print('n lines', len(vals), 'min line value', min(vals), 'zero lines', sum(1 for x in vals if x == 0))
print('tr(HG)*L*Lg', Z.real_of(Z.trace_prod(Hi, Gi)))
# mutation 1: negate H
Hn = [[(-p, -q) for (p, q) in row] for row in Hi]
print('negated H:', Z.check_pair(bases, w1, w2, Hn, Gi)[:2])
# mutation 2: replace G by I/3 scaled (trace test against identity)
I3 = [[(1, 0) if i == j else (0, 0) for j in range(3)] for i in range(3)]
print('G -> I:', Z.check_pair(bases, w1, w2, Hi, I3)[:2])
# mutation 3: change a word entry
w1m = list(w1); w1m[3] = (w1m[3] + 1) % 3
print('word mutated:', Z.check_pair(bases, w1m, w2, Hi, Gi)[:2])
# mutation 4: perturb an H off-diagonal entry
Hp = copy.deepcopy(Hi); Hp[0][1] = (Hp[0][1][0] + L * 50, Hp[0][1][1]); Hp[1][0] = Z.zconj(Hp[0][1])
print('H perturbed:', Z.check_pair(bases, w1, w2, Hp, Gi)[:2])
# mutation 5: non-Hermitian
Hq = copy.deepcopy(Hi); Hq[0][1] = (Hq[0][1][0] + 1, Hq[0][1][1])
print('H non-Hermitian:', Z.check_pair(bases, w1, w2, Hq, Gi)[:2])
# test common-ray branch: pair of identical words -> all rays common
print('identical words (all rays common):', Z.check_pair(bases, w1, w1, Hi, Gi)[:2])
# PSD-on-perp sanity: H = identity is PSD on any perp; H = -I is not
print('psd_on_perp(I)=', Z.psd_on_perp(I3, bases[1][0]), ' psd_on_perp(-I)=', Z.psd_on_perp([[(-1,0) if i==j else (0,0) for j in range(3)] for i in range(3)], bases[1][0]))
# H = a a^dag (rank one along ray a) is zero on a^perp -> PSD; H = -(a a^dag) also zero on a^perp -> PSD (boundary)
a = bases[2][1]
Haa = [[Z.zmul(a[i], Z.zconj(a[j])) for j in range(3)] for i in range(3)]
print('psd_on_perp(+-aa^dag, a)=', Z.psd_on_perp(Haa, a), Z.psd_on_perp([[(-x[0], -x[1]) for x in r] for r in Haa], a))
# H = -(b b^dag) with b a different ray: negative on a^perp in general
b = bases[3][0]
Hbb = [[(-Z.zmul(b[i], Z.zconj(b[j]))[0], -Z.zmul(b[i], Z.zconj(b[j]))[1]) for j in range(3)] for i in range(3)]
print('psd_on_perp(-bb^dag, a)=', Z.psd_on_perp(Hbb, a))
# charpoly PSD sanity: diag(1,1,-1) not PSD; Hermitian PSD example
D = [[(1,0),(0,0),(0,0)],[(0,0),(1,0),(0,0)],[(0,0),(0,0),(-1,0)]]
print('charpoly_psd(diag(1,1,-1))=', Z.charpoly_psd(D)[0], ' charpoly_psd(aa^dag)=', Z.charpoly_psd(Haa)[0])
# orthogonality check of the rays used in a line: v must be orthogonal to a and b
a, b = R1[0], R2[1]
v = Z.vconj(Z.vcross(a, b))
print('a^dag v =', Z.herm_ip(a, v), ' b^dag v =', Z.herm_ip(b, v))
