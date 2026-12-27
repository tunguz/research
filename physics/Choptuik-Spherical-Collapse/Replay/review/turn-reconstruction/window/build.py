"""Stage 4 terminal bracket. Only raw data, definitions and the new RT chart."""
import argparse
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
from itertools import zip_longest

if __package__:
    from . import bounds
else:
    import bounds

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
S = 1 << 44
C = 1 << 50
T = 1 << 58
LIMIT = F("3.63e-14")
PINS = {
    "weight": "56c8743b059f3082dbc2fd3428a45afa3e524bbdd68b40e697f6fc0ebd09ad3f",
    "quadratic_profile": "6f19ecfc6da39cc0b96f043d0a56b014b98c33a2a184f883946116ab00033ed0",
    "refined_mode": "02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018",
    "-2": "e9af8d47b020793bbd1066ec8cdca08560ce38f5d30233159f8ceda6a8ba4b95",
    "-1": "2cb6f74744ce2ef2e322bde1900698e2fac2a7bba4461b2aad13ce05d7be2bb7",
    "0": "e6a117b604f0bc0cb6d73e1904f16d0d7e2a89181b1051755490589dc28c1136",
    "1": "4e4178458b7f48380584c226dea31fedc55dea240d1806dfe286c993ba8eda44",
    "2": "c96dd689583dd38401581547e4e7865142f4c677f07bbbd2585051dc0582f78c",
}
BASE_ERR = [[F('3.907e-22'), F('6.564e-21')], [F('2.788e-21'), F('9.981e-20')]]
TRIAL_M = F("100.15346556405219474910905")
CHART_PIN = '461ca05adebf07c2f57610679e9a2efacd958459e464be7893800073a7bf0ce2'


def check(test, reason):
    if not test:
        raise ValueError(reason)


def load(key, path, compressed=False):
    data = path.read_bytes()
    if compressed:
        data = gzip.decompress(data)
    check(sha256(data).hexdigest() == PINS[key], 'identity '+key)
    return json.loads(data)


def ceil(x):
    return x.__ceil__()


def derivative(row):
    d = [0]*(len(row)-1)
    odd, even = 0, 0
    for j in range(len(row)-1, 0, -1):
        if j % 2:
            odd += row[j]*j
            d[j-1] = odd*(2 if j == 1 else 4)
        else:
            even += row[j]*j
            d[j-1] = even*4
    return d or [0]


def wave(a):
    n = len(a)
    out = [4*x for x in a]
    for i,x in enumerate(derivative(a)):
        out[i] += x
        out[abs(i-1)] += F(x,2)
        out[i+1] += F(x,2)
    check(all(v.denominator == 1 and v % 2 == 0 for v in out), 'wave parity')
    return [int(v//2) for v in out]


def mass(a):
    return sum(map(abs,a))


def encode(a, denominator, radius, cells):
    # The kernel needs only the center polynomial at one time.
    c = [(v*C+denominator//2)//denominator for v in a]
    check(0 < len(c) <= 256 and mass(c) < 2**62, 'dot product range')
    rounding = F(len(c), 2*C)
    impulse = sum(j*(j-1)*abs(x) for j,x in enumerate(c))
    recurrence = F(impulse, 2*C*T)
    chord = F(mass(derivative(derivative(c))), 8*cells*cells*C)
    # Chord is charged to the quantized center. Grid charges are uniform.
    fee = ceil((radius + rounding + recurrence + chord)*S)
    return (fee, c)


def time_center(rows, denom, center, width):
    # Clear the common denominator after evaluating each time polynomial.
    # Every term is in spatial Chebyshev coordinates.
    j = len(rows)-1
    times = [center.numerator**k * center.denominator**(j-k) for k in range(j+1)]
    vals = [sum(t*x for t,x in zip(times,a,strict=True))
            for a in zip_longest(*rows, fillvalue=0)]
    radius = width * F(sum(k*mass(row) for k,row in enumerate(rows)), denom)
    return vals, denom * center.denominator**j, radius


def basis_slabs(lin):
    polys = [load(str(i), lin/str(i)/'128.gz', True) for i in range(-2,3)]
    # Integer coefficient rows for exact quintuple interpolation at unit spacing.
    formulas = [(1,[0,0,1,0,0]), (12,[1,-8,0,8,-1]), (24,[-1,16,-30,16,-1]),
                (12,[-1,2,0,-2,1]), (24,[1,-4,6,-4,1])]
    for h,(d,c) in enumerate(formulas):
        for i in range(5):
            check(sum(z*k**i for k,z in zip(range(-2,3),c)) == (d if i==h else 0),
                  'stencil')
    result = []
    for f in range(2):
        all_fields = []
        for k,(d,c) in enumerate(formulas):
            rows = []
            for j in range(24):
                data = [p[f][j] for p in polys]
                rows.append([sum(a*b for a,b in zip(c,col,strict=True))
                             for col in zip_longest(*data, fillvalue=0)])
            all_fields.append((rows,d << (164-27*k)))
        result.append(all_fields)
    return result


def input_text(chart,lin,cells):
    check(1024 <= cells <= 2**20 and not (cells & (cells-1)),'mesh')
    weight = load("weight", ROOT/'review/escape-independent/weight.json')
    check(len(weight)==129 and min(weight)*41>10000 and max(weight)<5300,'weight')
    base = ROOT/'plan/centre_cone/results'
    mode = load("refined_mode",base/'bondi_stage4_refined_mode.json')
    quad = load("quadratic_profile",base/'bondi_stage4_quadratic_profile.json')
    check(mode['denominator']==2**160 and quad['bits']==54,'mode')
    raw = chart.read_bytes()
    check(sha256(raw).hexdigest()==CHART_PIN,'new trial chart digest')
    key = json.loads(raw)['scalars']['tau']
    lower,upper = (F(x,2**320) for x in key)
    check(F('.51314') < lower <= upper < F('.513141') and
          upper-lower < F('1e-50'), 'chart interval')
    a,b = [500*(z+s*F('1e-13'))-257 for z,s in [(lower,-1),(upper,1)]]
    check(-1 < a <= b < 1, 'slab inclusion')
    center = F(((a+b)*2**63).__floor__(),2**64)
    width = max(abs(center-a),abs(b-center))
    fields = basis_slabs(lin)
    packets = []
    for i,field in enumerate(fields):
        e0,e1 = BASE_ERR[i]
        rows,d = field[0]
        third = sum(mass(derivative(derivative(derivative(r)))) for r in rows)
        h = F('1e-19')
        second = 2*(e1/2**14)/h + (10**16+F(third,d))*h/2
        for extra in (e0/2**14, e1/2**14, second):
            vals,den,rad = time_center(rows,d,center,width)
            packets.append(encode(vals,den,rad+extra,cells))
            rows = [derivative(r) for r in rows]
        rows,d = field[1]
        for extra in (e0+F('7.4e-14'), e1+F('.00006' if i==0 else '.012')):
            vals,den,rad = time_center(rows,d,center,width)
            packets.append(encode(vals,den,rad+extra,cells))
            rows = [derivative(r) for r in rows]
        rows,d = field[2]
        tail = sum(LIMIT**(k-2)*F(sum(map(mass,rr)),dd)
                   for k,(rr,dd) in enumerate(field) if k>=3)
        vals,den,rad = time_center(rows,d,center,width)
        packets.append(encode(vals,den,rad+tail,cells))
    packets += [encode(derivative(wave(mode['n_chebyshev'])),2**160,F('0.000012'),cells),
                encode(wave(quad['n_chebyshev']),2**54,0,cells)]
    lo = ((TRIAL_M-F('5.5e-14'))*S).__floor__()
    hi = ceil((TRIAL_M+F('5.5e-14'))*S)
    items = [[cells,lo,hi,ceil(LIMIT*S),ceil(F('4e-13')*S)],weight]
    for fee,row in packets:
        items.append([len(row),fee,*row])
    return '\n'.join(' '.join(map(str,row)) for row in items)+'\n'


def compile_kernel(directory):
    program = directory/'bracket'
    subprocess.run(['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',
                    '-fsanitize=undefined','-fno-sanitize-recover=undefined',
                    str(HERE/'bracket.cpp'),'-o',str(program)],check=True)
    return program


def evaluate(program, payload):
    proc = subprocess.run([str(program)],input=payload,text=True,capture_output=True)
    if proc.returncode:
        raise ArithmeticError(proc.stderr[:3000])
    return json.loads(proc.stdout)


UPPER = dict(A_L='2', A_M='3', H_L='20', H_M='20', L='.57', M='2.1',
             Ly='1.2', My='26', Z_tau='5', M_tau='24', Z_tautau='60',
             M_tautau='250', Z_mixed='100', M_mixed='100', f0='38',
             lambda_abs='.8', DX='.23', nominal='52.732')
LOWER = dict(speed_min='3.30',E_min='.29',L_min='.21')


def certify(raw,cells):
    y = dict(raw)
    y['lambda_abs'] = y.pop('lambda')
    limits = dict(UPPER)
    if cells==2**20:
        limits['nominal']='4.151'
    elif cells==2**19:
        limits['nominal']='7.022'
    for k,u in limits.items():
        check(0 <= y[k] < F(u)*S, 'failed upper bound '+k)
    for k,l in LOWER.items():
        check(y[k] > F(l)*S, 'failed lower bound '+k)
    check(0<=y['max_cell']<cells,'invalid maximizer')
    return dict(scale=S, cells=cells, raw=y, upper=limits, lower=LOWER,
                scalar=bounds.verify(y,S))


def build(out,chart,lin,cells):
    check(out.resolve()!=HERE,'use a separate output directory')
    payload=input_text(chart,lin,cells)
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as work:
        program=compile_kernel(Path(work))
        report=certify(evaluate(program,payload),cells)
    report.update(status='PASS_WINDOW_SECTION_GIVEN_INPUTS',
                  source_sha256={p:sha256((HERE/p).read_bytes()).hexdigest()
                                 for p in ['build.py','bounds.py','bracket.cpp']},
                  inputs=PINS, trial_chart_sha256=CHART_PIN,
                  kernel_input_sha256=sha256(payload.encode()).hexdigest(),
                  hypotheses=['RT, echo, chart identities, smooth first variations',
                              'terminal trial transport, dual 2^-14 weighting',
                              'all-phase field and gauge bounds, spectral and slope inputs',
                              'base trajectory bounds and weighted 1410 row',
                              'small-amplitude path comparison'])
    (out/'certificate.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print(report['status'],cells,'cells, nominal <',report['upper']['nominal'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--chart',type=Path,default=ROOT/'tmp/turn-reconstruction/trial/chart.json')
    p.add_argument('--lin',type=Path,default=ROOT/'tmp/stage4-shape/lin')
    p.add_argument('--cells',type=int,default=2**20)
    build(**vars(p.parse_args()))
