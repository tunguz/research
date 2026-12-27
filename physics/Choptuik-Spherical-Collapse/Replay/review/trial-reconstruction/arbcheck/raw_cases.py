"""Choose probes directly from the defining RT and degree-192 tables."""
from fractions import Fraction as F
from hashlib import sha256
import json
import lzma
from pathlib import Path

from flint import arb, arb_mat

from .differential import fixed
from .integer_oracle import PI, S, ONE, ZERO, exp, log, powers, radial_weights, rational

ROOT = Path(__file__).resolve().parents[3]
RT = ROOT/"output/verification/inputs/rt/RefAplusB.dat.xz"
PROFILE = ROOT/"plan/centre_cone/results/bondi_stage4_refined_mode.json"
RT_HASH = "db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9"
PROFILE_HASH = "02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018"
D = 1 << 650
X_VALUES = [F(i,8) for i in range(9)]


def require_hash(data, expected):
    if sha256(data).hexdigest() != expected:
        raise ValueError("unrecognized input")


def profile():
    raw = PROFILE.read_bytes()
    require_hash(raw, PROFILE_HASH)
    ns = json.loads(raw)["n_chebyshev"]
    if len(ns) != 193 or any(type(a) is not int for a in ns):
        raise ValueError("expected degree-192 dyadic coefficients")
    return ns


def parse_field(raw, parity):
    if not raw.startswith(b"(((") or not raw.endswith(b")))"):
        raise ValueError("RT encoding")
    rows = raw[3:-3].split(b")),((")
    if len(rows) != 450:
        raise ValueError("RT time count")
    chosen = {}
    for m, row in enumerate(rows):
        cells = row.split(b"),(")
        if len(cells) != 1350:
            raise ValueError("RT radial count")
        a, b = zip(*(tuple(map(int, cell.split(b","))) for cell in cells), strict=True)
        if m == 0 and any(b):
            raise ValueError("nonreal constant mode")
        if m % 2 != parity:
            if any(a) or any(b):
                raise ValueError("parity")
        else:
            chosen[m] = a, b
    return chosen


def read_rt():
    raw = lzma.decompress(RT.read_bytes())
    require_hash(raw, RT_HASH)
    lines = raw.splitlines()
    if len(lines) != 34 or lines[2] != b"TwoExp -650" or not lines[3].startswith(b"coeff "):
        raise ValueError("RT scale")
    for i in (19,33):
        if lines[i-6:i] != [b"Field",b"TwoExp -650",b"off_m 0",b"off_n 0",b"num_m 450",b"num_n 1350"]:
            raise ValueError("RT dimensions")
    return int(lines[3][6:]), parse_field(lines[19],0), parse_field(lines[33],1)


def finite_probe(field):
    """Choose a dyadic point near an axis crossing. Never treat it as the turn."""
    coef = {m: tuple(2*sum(col[0::4])-2*sum(col[2::4])-col[0] for col in row)
            for m,row in field.items()}

    def sign(t):
        val = ZERO
        for m,(c,s) in enumerate(powers(fixed(t).div(2),450)):
            if m in coef:
                a,b = coef[m]
                val = val + c.scale(a) - s.scale(b)
        if val.lo > 0:
            return 1
        if val.hi < 0:
            return -1
        raise ArithmeticError("no sign")

    l, h = F(1,4), F(3,8)
    if sign(l) != 1 or sign(h) != -1:
        raise ArithmeticError("missing bracket")
    for _ in range(96):
        t = (l+h)/2
        if sign(t) > 0:
            l = t
        else:
            h = t
    return (l+h)/2


def chart_constants(audit, nu_int, field):
    check = audit.check
    v = arb((nu_int,-650))
    nu = rational(nu_int,D)
    check("nu", v, nu)
    check("rho", (-2*arb.pi()*v).exp(), exp(-(PI*nu).scale(2)))
    row = field[0][0]
    b = 2*sum(row)-row[0]
    check("clock", 2*arb.pi()*(v-arb((b,-650))), (PI*(nu-rational(b,D))).scale(2))
    for r in (F(13,10),F(201,200)):
        # Compute rational ellipse constants directly from r.
        a, b = (r+1/r)/2, (r-1/r)/2
        p = (3-a)/2
        delta = 2*(a-1)/p**2
        R = arb(r.numerator)/r.denominator
        A, B = (R+1/R)/2, (R-1/R)/2
        P = (3-A)/2
        Delta = 2*(A-1)/(P*P)
        fac = (B/(4*P*v)).exp()
        radial = (1+Delta).sqrt()+Delta.sqrt()
        ref_time = exp(fixed(b/(4*p))/nu)
        ref_radial = fixed(1+delta).square_root()+fixed(delta).square_root()
        w = ONE
        for m in range(450):
            check("ellipse-time",fac**m,w)
            w = w*ref_time
        w = ONE
        for j in range(1350):
            check("ellipse-radial",radial**j,w)
            w = w*ref_radial


def ray_cases(audit, nu_int, trial_t, field2, field4):
    check = audit.check
    data = field2 | field4
    if set(data) != set(range(450)):
        raise ArithmeticError("RT parity split")
    exact_data = [col for m in range(450) for col in data[m]]
    rows = []
    rays = []
    for x in X_VALUES:
        xi = (x-1)/(x+1)
        # Full radial sum using a common exact denominator.
        weights, unit = radial_weights(xi.numerator,xi.denominator,1350)
        targets = [sum(w*a for w,a in zip(weights,col,strict=True) if a and w)
                   for col in exact_data]
        u = arb(x.numerator)/x.denominator
        z = (u-1)/(u+1)
        # Balanced Chebyshev recurrence in Arb for the challenged expression.
        table = [arb(1), z]
        for j in range(2,1350):
            k = j//2
            table.append(2*table[k]*table[j-k]-table[j%2])
        table = [table[0]] + [2*t for t in table[1:]]
        for y,w in zip(table,weights,strict=True):
            check("radial-basis",y,F(w,unit))
        rows.append(table)
        t = fixed(trial_t)+log(fixed(2/(1+x)))/rational(nu_int,D)
        at = arb(trial_t.numerator)/trial_t.denominator+(arb(2)/(1+u)).log()/arb((nu_int,-650))
        check("ray-time",at,t)
        rays.append((targets,unit,t,at))
    # Apply the real matrix product to both parities and both components.
    coefficients = arb_mat([[arb((a,-650)) for a in col] for col in exact_data])
    result = arb_mat(rows)*coefficients.transpose()
    for i,(targets,unit,t,at) in enumerate(rays):
        for j,target in enumerate(targets):
            check("radial-sum",result[i,j],F(target,D*unit))
        ref = [ZERO,ZERO]
        observed = [arb(0),arb(0)]
        for m,(c,s) in enumerate(powers(t.div(2),450)):
            sn,cs = (at*m/2).sin_cos()
            check("ray-cos",cs,c)
            check("ray-sin",sn,s)
            a,b = targets[2*m:2*m+2]
            k = int(m!=0)+1
            ref[m%2] = ref[m%2] + (c.scale(a)-s.scale(b)).scale(k)
            observed[m%2] += k*(cs*result[i,2*m]-sn*result[i,2*m+1])
        for p in range(2):
            check(f"finite-field-{2+2*p}",observed[p],
                  F(ref[p].lo,D*unit*S),F(ref[p].hi,D*unit*S))
