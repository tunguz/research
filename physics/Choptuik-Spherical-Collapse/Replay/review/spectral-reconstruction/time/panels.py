"""From fresh optical knot data to a certified continuum source on every half step."""
import argparse
from fractions import Fraction as F
from hashlib import file_digest
from math import comb, factorial
from pathlib import Path
import json

import numpy as np

from rational_strip import K, ceildiv, require, sqrtup, strip, up

U = 1 << 42
J = 1024
DEN = 3840
BANDS = ((0,49), (49,65), (65,81), (0,17), (17,33), (33,49))
LIMITS = tuple(map(F, ("3.950e-7", "1.317e-4", ".013718")))
P_LIMIT = F("4.266e-10")


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, indent=2, default=str, sort_keys=True,
                               allow_nan=False)+"\n")


def array(path, shape):
    a = np.load(path, mmap_mode="r", allow_pickle=False)
    require(a.shape == shape and a.dtype.str == "<f8" and a.flags.c_contiguous,
            "expected C-order binary64 array")
    return a


def lattice(x, exact=False):
    """Truncate a finite binary64 number in units 1/U by unsigned shifts."""
    require(x.dtype.str == "<f8", "binary64")
    raw = x.view("<u8")
    mantissa = raw & ((1 << 52) - 1)
    exponent = (raw >> 52) & 2047
    require(int(exponent.max()) <= 1033, "binary64 range")
    mantissa += (exponent != 0).astype("<u8") << 52
    shift = np.minimum(1033-np.maximum(exponent, 1), 63)
    a = mantissa >> shift
    if exact:
        require(np.array_equal(a << shift,mantissa), "non-lattice readback")
    return np.where(raw >> 63, -a.astype("<i8"), a.astype("<i8"))


def squared_error(x, q):
    """Upward squared Frobenius error in units (2^-40 / U)^2."""
    total = 0
    for v,w in zip(x.ravel().tolist(),q.ravel().tolist(),strict=True):
        a,b = v.as_integer_ratio()
        z = ceildiv(abs(a*U-b*w) << 40, b)
        total += z*z
    return total


def normsq(x):
    """Exact squared Frobenius norm, unscaled. No fixed-width products."""
    require(x.dtype.str == "<i8", "signed int64")
    return sum(t*t for t in x.ravel().tolist())


def maxabs(x):
    return max(-int(x.min()), int(x.max()))


def guard(x, cost):
    require(maxabs(x)*cost < 1 << 63, "signed int64 accumulator")


def stencils():
    """Inverse Vandermonde by rational elimination, both half-step coordinates."""
    tables = []
    for side in range(2):
        nodes = [2*j-side for j in range(-2,4)]
        rows = [[F(s**k) for k in range(6)]+[F(i==j) for j in range(6)]
                for i,s in enumerate(nodes)]
        for i in range(6):
            pivot = rows[i][i]
            require(pivot, "nonsingular stencil")
            rows[i] = [v/pivot for v in rows[i]]
            for j in range(6):
                if j != i:
                    f = rows[j][i]
                    rows[j] = [a-f*b for a,b in zip(rows[j], rows[i])]
        weights = [[int(v*DEN) for v in row[6:]] for row in rows]
        for k in range(6):
            for j,s in enumerate(nodes):
                require(sum(w[k]*s**p for p,w in enumerate(weights)) == DEN*(j==k),
                        "cardinal test")
        tables.append(weights)
    return tables


def diff(data, j, k):
    """Central cyclic differences, j=2 or 6."""
    require(j in (2,6), "difference order")
    values = [data[(k+r-j//2)%J] for r in range(j+1)]
    return sum(((-1)**r*comb(j,r))*a for r,a in enumerate(values))


def make_panel(block, weights):
    # Three-dimensional array with power index leading. The caller guards
    # every dot product by the largest sample times the absolute row sum.
    raw = np.tensordot(np.asarray(weights, dtype="<i8"), block, axes=([1],[0]))
    return raw//DEN


def check_panel(q, block, side):
    """Certify the stored coefficients without using the proposal stencils."""
    # At the interpolation nodes the value of the target is the known
    # signed integer X. Subtract the proposed polynomial at those points.
    nodes = [2*j-side for j in range(-2,4)]
    values = []
    limit = max(maxabs(q), maxabs(block))
    for node, target in zip(nodes,block):
        acc = q[-1]
        for row in q[-2::-1]:
            require(abs(node)*maxabs(acc)+limit < 1 << 63, "Horner product")
            acc = node*acc+row
        require(maxabs(acc)+limit < 1 << 63, "Horner subtraction")
        values.append(target-acc)
    # Recover each fractional residue by forward differences in the Newton
    # basis. A correctly floored panel has errors < 1 in lattice units.
    diffs = np.stack(values)
    require(maxabs(diffs) <= 9331, "node interpolation")
    require(6*9331*32*DEN*7**5 < 1 << 63, "Newton arithmetic")
    residue = np.zeros_like(q)
    poly = [1]
    for k,node in enumerate(nodes):
        mult = DEN//((1 << k)*factorial(k))
        for j,t in enumerate(poly):
            residue[j] += (mult*t)*diffs[0]
        poly = [a-node*b for a,b in zip([0]+poly,poly+[0])]
        diffs = np.diff(diffs,axis=0)
    require(int(residue.min()) >= 0 and int(residue.max()) < DEN, "floor residues")
    # Convert the degree-5 power polynomial to its six Bernstein controls.
    guard(q, 60)
    controls = [sum((10*comb(r,k)//comb(5,k))*q[k] for k in range(r+1))
                for r in range(6)]
    return [normsq(residue.sum(axis=0)),max(map(normsq,controls))]


def derivative(order, maximum, allowance):
    # pi < 22/7. The denominator decreases with the upper step length.
    h = F(44,7*J)
    denom = 1 - (K*h)**2*(F(1,4)+F(order,12))/2
    require(denom > 0, "Bernstein denominator")
    return up((sqrtup(F(maximum))/U+(1 << order)*allowance)/denom)


def certify(a, knots, b, rows):
    require(len(rows)==J and all(len(row["Q2"])==len(BANDS)
            and len(row["panels"])==2 for row in rows), "complete rows")
    require(0 < a <= F("1e-13") and len(knots)==len(BANDS)
            and min(knots)>0 and b>0, "spatial and strip parameters")
    # All residuals are squared in integer grids until this final step.
    max_res = max(row["low_residual"] for row in rows)
    max_d6 = max(row["P6"] for row in rows)
    polys = [p for row in rows for p in row["panels"]]
    p_norm = up(sqrtup(max(p[1] for p in polys))/(10*U))
    floor = up(sqrtup(max(p[0] for p in polys))/(DEN*U))
    residual = up(sqrtup(max_res)/(U << 40))
    e = a + b + residual
    d6 = derivative(6,max_d6,e)
    p_error = up(b + F(225,64*720)*d6 + F(89,64)*e + floor)
    require(p_error < P_LIMIT, f"low continuum error {p_error}")
    costs = []
    for i,(l,r) in enumerate(BANDS):
        rounding = sqrtup(176*(r-l))/U
        max_d2 = max(row["Q2"][i] for row in rows)
        d2 = derivative(2,max_d2,a+b+rounding)
        high = up(knots[i]+2*b+d2/8)
        combined = sqrtup(high**2+p_error**2)
        if i < len(LIMITS):
            require(combined < LIMITS[i], f"band {l}..{r-1} error {combined}")
        costs.append(dict(first=l,last=r-1,knot=knots[i],B2=d2,
                          Q=high,error=combined))
    return dict(packet_at_knots=a, low_knot_residual=residual, floor=floor,
                B6=d6, low_error=p_error, polynomial_norm=p_norm, bands=costs)


def produce(spatial, out, alternate=None):
    low = spatial/"spatial.npy"
    high = spatial/"spatial_tail.npy"
    cert = spatial/"certificate.json"
    proposed = low if alternate is None else alternate
    paths = dict(spatial=low,spatial_tail=high,certificate=cert,proposal=proposed)
    hashes = {k:digest(p) for k,p in paths.items()}
    metadata = json.loads(cert.read_text())
    require(all(metadata["sha256"][paths[k].name]==hashes[k]
                for k in ("spatial","spatial_tail")), "spatial digest mismatch")
    require(metadata["bands_exclusive"] == [list(pair) for pair in BANDS]
            and metadata["knots"] == J and metadata["columns"] == J*81,
            "spatial coverage and band order")
    a = F(metadata["error"])
    knots = list(map(F,metadata["bands"]))
    reference = array(low,(J,81,81))
    X = lattice(array(proposed,(J,81,81)))
    Y = lattice(array(high,(J,176,81)))
    tables = stencils()
    guard(X,max(64,max(sum(map(abs,w)) for table in tables for w in table)))
    guard(Y,4)
    proof = strip()
    shape = (2*J,6,81,81)
    target = out/"temporal.npy"
    output = np.lib.format.open_memmap(target,mode="w+",dtype="<f8",shape=shape)
    log = []
    for k in range(J):
        error = squared_error(reference[k],X[k])
        low6 = normsq(diff(X,6,k))
        high2 = diff(Y,2,k)
        q2 = [normsq(high2[:,l:r]) for l,r in BANDS]
        block = X[[(k+r)%J for r in range(-2,4)]]
        costs = []
        for i,table in enumerate(tables):
            q = make_panel(block,table)
            output[2*k+i] = np.ldexp(q.astype("<f8"),-42)
            check = lattice(output[2*k+i], exact=True)
            require(np.array_equal(check,q),"exact binary64 panel")
            costs.append(check_panel(check,block,i))
        log.append(dict(low_residual=error,P6=low6,Q2=q2,panels=costs))
    output.flush()
    del output
    require(hashes=={k:digest(p) for k,p in paths.items()},"input changed")
    bounds = certify(a,knots,proof["fourier_error"],log)
    write(out/"rows.json",log)
    result = dict(status="PASS_CONDITIONAL",inputs=hashes,shape=shape,
                  temporal_sha256=digest(target),rows_sha256=digest(out/"rows.json"),
                  strip=proof,bounds=bounds)
    write(out/"certificate.json",result)
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--spatial",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--low-alternate",type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=False)
    result = produce(args.spatial,args.out,args.low_alternate)
    print(json.dumps(result["bounds"],indent=2,default=str))
