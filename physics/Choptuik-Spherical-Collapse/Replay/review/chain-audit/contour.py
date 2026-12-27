"""Alternative count and rational joins conditional on Stage 1 and 2 witnesses."""
import json
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
S, T = BASE / 'spectral-independent', BASE / 'trial-independent'


def need(ok, what):
    if not ok:
        raise ValueError(what)


def read(directory, name='certificate'):
    return json.loads((directory / (name + '.json')).read_bytes())


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def root(x):
    scale = 10**48
    return Q(isqrt(x.numerator*scale**2 // x.denominator)+1, scale)


def decimal(x, digits=8, up=True):
    scale = 10**digits
    m = -(-x*scale // 1) if up else x*scale // 1
    return f'{m//scale}.{m%scale:0{digits}d}'


def expup(x):
    # After term 55 the positive remainder is bounded by a geometric series.
    y = abs(x)
    need(y < 57, 'series tail')
    z = t = Q(1)
    for i in range(1, 56):
        t *= y/i
        z += t
    return z+t*y/56/(1-y/57) if x > 0 else 1/z


def atan_inverse(t):
    a = sum(Q((-1)**j, (2*j+1)*t**(2*j+1)) for j in range(33))
    return a-Q(1, 67*t**67), a


def log_range(x):
    # 6 log(2) + log(x/64) via positive atanh series through degree 89.
    r = (x-64)/(x+64)
    need(0 < r < Q(1, 3), 'log range')
    a = b = Q(0)
    for k, y in [(6, Q(1, 3)), (1, r)]:
        a += k*sum(2*y**i/i for i in range(1, 90, 2))
        b += k*2*y**91/(91*(1-y**2))
    return a, a+b


def count(data):
    model = data['model_1024']
    p = model[74:]
    need(model[:74] == [0]*74 and len(p) == 8 and p[-1] == 1024, 'model')

    def value(x):
        return sum(v*x**j for j, v in enumerate(p))

    pairs = [(-Q(1, 4), -Q(1, 5)), (-Q(1, 16), -Q(1, 20)),
             (Q(10, 9), 2), (3, 4), (111, 112)]
    for a, b in pairs:
        need(value(a)*value(b) < 0, 'real root')
    # Two more roots in a disk disjoint from all five brackets.
    c, r = -Q(1, 80), Q(1, 64)
    coeff = [sum(comb(j, k)*v*c**(j-k)*r**k for j, v in enumerate(p) if j >= k)
             for k in range(8)]
    need(abs(coeff[2]) > Q('.95') and sum(map(abs, coeff))-abs(coeff[2]) < Q('.649'),
         'quadratic dominance')
    floor = Q(3, 4)*Q(15, 16)*(1+c-r)**2*Q(1, 9)*2*110
    need(floor > 16 and 0 <= Q(data['det_change']) < Q('.001347'), 'determinant transfer')
    need(data['inside'] == 74+2+2 and data['outside'] == 3, 'count mismatch')
    return decimal(floor, up=False)


def trial(cert, finite):
    for name, digest in cert['evidence'].items():
        file = T / name[6:] if name.startswith('trial/') else S / name
        need(sha(file) == digest, name)
    ref, unit = read(T), read(T, 'normalization')
    for name in ['transport', 'chart', 'phase', 'defects']:
        file = name+'.json'
        need(ref['sha256'][file] == sha(T/file), file)
    tube, chart = read(T, 'transport'), read(T, 'chart')
    e = Q('1e-18')
    need(unit['anchor_sha256'] == finite['anchor_sha256'] == sha(T/'anchor.json') and
         0 < Q(unit['norm_up']) < 1+e and 0 <= Q(unit['projection_error_up']) < e, 'anchor')
    need(tube['denominator'] == 2**212 and tube['tangent_weight_denominator'] == 2**14 and
         len(tube['slabs']) == 129 and tube['order'] == ['V', 'U', 'V_eta', 'U_eta'], 'units')
    total = Q(chart['nominal'])
    for name, num in zip(tube['order'], tube['slabs'][-1]['unscaled'], strict=True):
        gain = Q(chart['gain_'+name])
        need(num >= 0 and gain > 0, 'trial error')
        total += gain*num/2**212
    delta = Q(ref['total_up'])
    need(0 <= Q(chart['nominal']) <= total == Q(ref['total_exact_upper_fraction'])
         <= delta < Q('6.104e-16'), 'residual')
    need(ref['m'] == chart['trial_m'] == cert['dominant']['trial'] ==
         '100.15346556405219474910905' and ref['rt_radius'] == '2^-277', 'trial target')
    return e, delta, Q(ref['m'])


def run():
    rt, cert, f = read(BASE/'rt-independent'), read(S), read(S, 'finite')
    e, delta, m = trial(cert, f)
    high, bands = read(S, 'high'), read(S, 'temporal')['bands']
    need(rt['reference'] == high['rt'] == read(S, 'spatial')['raw'], 'RT data')
    # Use the hull of the Stage 1 and trial intervals as a join check.
    def hull(name):
        (a, b), (c, d) = [tuple(map(Q, h[name])) for h in (rt['geometry'], read(T, 'phase'))]
        lo, hi = map(Q, cert[name])
        need(0 < lo <= min(a, c) <= max(a, c) <= min(b, d) <= max(b, d) <= hi, name)
        return min(a, c), max(b, d)

    T0, T1 = hull('T')
    n0, n1 = hull('nu')
    a, b = atan_inverse(5)
    x, y = atan_inverse(239)
    L0, L1 = 2*(16*a-4*y), 2*(16*b-4*x)  # Machin formula
    need(expup(T1-2*n0*L0) < Q('.9') and Q('2.87') < 1/expup(-n0*L0)
         < expup(n1*L1) < Q('2.88'), 'free and gauge')
    Z, N = Q(high['NQ']), Q(high['N_H_H'])
    eps = [Q(row['epsilon']) for row in bands]
    need([v['columns'] for v in bands] == [[0, 48], [49, 64], [65, 80]] and
         min(*eps, Z, N) > 0 and N**2 >= Q(3, 2)*Q(high['N_L2_H'])**2, 'source')

    def price(row):
        vals = list(map(Q, row))
        need(min(vals) >= 0, 'gain')
        return sum(u*v for u, v in zip(eps, vals, strict=True))

    D, F = f['inner'], f['forward']
    floor = count(D)
    need(D['weight'] == '0.045' and F['weight'] == '0.715', 'weights')
    a = Q('.045')+n0/2-Z
    q = expup(T1+L0*(Q('.045')-2*n0))
    r = Q('.9')
    need(a > 0 and Q('.045') < 2*n0 < Q('.715') and q < Q(D['q']) < r, 'circle')
    gains = list(zip(*D['gains'], strict=True))
    b, d = map(price, gains)
    s, t = [sum(map(Q, row)) for row in gains]
    cost = root(b*b+(Z*b*b+n1*d*d)/(2*a))
    need(cost < Q('.450032'), 'feedback')
    path = (1/a+s*(1+Z/a)+t*root(n1/(2*a)))/(1-cost)
    initial = root(2*(N*path**2+path)/((r/q)**2-1))
    R = initial*expup(N/500)*root(Q(500))/r+1/r
    need(path < 21168 and initial < 4292000 and R <= Q(cert['circle']['resolvent']) < 150600000
         and r*R <= Q(cert['circle']['inner_power_prefactor']) < 136000000, 'resolvent')

    q = expup(T1+L1*(Q('.715')-2*n0))
    need(q < Q(F['q']), 'endpoint')
    a = Q('.715')+n0/2-Z
    b, d = map(price, zip(*F['causal'], strict=True))

    def free(b, d):
        return root((b*Z)**2/(2*a)+n1*d*d)

    def paid(b, d):
        p = b*Z/(2*a)
        return root(b*b+(p+root(p*p+n1*d*d/(2*a)))**2)

    feedback = paid(b, d)
    need(feedback < Q('.112284'), 'forward feedback')
    rows = []
    need(all(Q(v) > 0 for row in F['controls'] for v in row), 'controls')
    for i, base in enumerate([price(F['observation']), free(b, d)]):
        g = base/(1-feedback)
        h = i*expup(-a*L0)+g*root(1/(2*a))
        low, orth = [(1-i)*Q(init)+i*free(*map(Q, ctl))+g*paid(*map(Q, ctl))
                     for init, ctl in zip(F['initial'], F['controls'], strict=True)]
        total = root(low*low+h*h)
        tilt = Q('4e-6')*total
        rows.append([q*total, q*(orth+tilt), q*(h+tilt)])
    cols = cert['forward']['columns']
    for old, row in zip(cols, zip(*rows, strict=True), strict=True):
        need(all(0 <= x <= Q(v) for x, v in zip(row, old, strict=True)), 'forward column')
    need(root(sum(row[0]**2 for row in rows)) <= Q(cert['forward']['operator_norm']) < 2010, 'norm')

    (s, t), (a, b), (c, d) = [tuple(map(Q, line)) for line in cols]
    det = (100-a)*(100-d)-b*c
    need(det > 0 and a < 100 and d < 100 and 55*a+b < 55*Q('41.25') and
         55*c+d < Q('41.25'), 'positive inverse and weighted contraction')
    K = root((100-d)**2+c*c+b*b+(100-a)**2)/det
    J = root((s*(100-d)+t*c)**2+(s*b+t*(100-a))**2)/det
    V = (1+e)/(1-e)
    err = (1+J*V)*delta/(1-e)
    tang = K*V*delta
    need((2*root(e)+tang)/(1-e) < Q('4e-6'), 'tilt')
    U = V+tang/(1-e)
    left = (1+J*U)/(1-e)
    proj = (1+e+tang)*left
    rem = (1+proj)*root(Q(55**2+1))*U
    dom = cert['dominant']
    for val, tag in [(K, 'K'), (J, 'J'), (err, 'mu_error'), (tang, 'tangent'), (left, 'left'),
                     (left*tang, 'overlap_error'), (rem, 'sharper_remainder'),
                     (rem+proj, 'sharper_full')]:
        need(val <= Q(dom[tag]), tag)
    need(tang < Q('1.85e-17') and left < Q('60.40') and rem < 3378 and rem+proj < 3438, 'exports')
    lo, hi = m-err, m+err
    x, y = map(Q, dom['mu'])
    need(100 < x <= lo < hi <= y < 101, 'dominant root')
    g0, g1 = T0/log_range(hi)[1], T1/log_range(lo)[0]
    x, y = map(Q, dom['gamma'])
    need(Q('.37396071601257403408') < x < g0 < g1 < y < Q('.37396071601257412325'), 'gamma')
    return dict(result='PASS_GIVEN_COMPONENT_WITNESSES', inside=78, outside=3,
                model_floor=floor, trial_up=decimal(delta, 36), feedback_up=decimal(cost),
                resolvent_up=decimal(R), forward_feedback_up=decimal(feedback),
                gamma=[decimal(g0, 22, up=False), decimal(g1, 22)])


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
