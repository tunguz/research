"""Fresh unweighted finite evolution certificate for the anchored core.

Input comprises exact binary64 power coefficients of the polynomial source
on each panel, with time increasing from 0 to 1. Output blocks are in
chronological order. See evolution.md for the proof and arithmetic contract.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys

import flint
from flint import arb, arb_mat, ctx
import numpy as np


PANELS, BLOCKS = 2048, 256
N, BANDS = 81, (49, 16, 16)
ORDER, BITS = 22, 144
FRACTION = 128
DIR = Path(__file__).resolve().parents[2] / "tmp/spectral-independent"
DEFAULT_INPUT, DEFAULT_OUTPUT = DIR / "temporal.npy", DIR / "blocks.bin"


def check(condition, name):
    if not condition:
        raise ValueError(name)


def inner_sum(terms):
    it = iter(terms)
    return sum(it, next(it))


def eye(n):
    out = arb_mat(n, n)
    for i in range(n):
        out[i, i] = 1
    return out


def frobenius(a):
    return sum(x*x for x in a.entries()).abs_upper().sqrt().upper()


def basis(nu, n=N):
    e = arb_mat(n, 1, [arb(0)] + [arb(2*j-1).sqrt() for j in range(1, n)])
    d = arb_mat(n, n)
    for j in range(1, n):
        d[j, j] = -nu*j
        for i in range(1, j):
            d[i, j] = -nu*e[i, 0]*e[j, 0]
    return d, e


def centered(B, D, half):
    """H(t) = half * (D + B((1+t)/2)), -1 <= t <= 1."""
    coeffs = [inner_sum(B[j]*(half*math.comb(j,k)/2**j)
                         for j in range(k,len(B))) for k in range(len(B))]
    coeffs[0] += D*half
    return coeffs


def solve(H, I, norms, order):
    """Polynomial at the midpoint, with uniform operator-norm error."""
    check(order >= len(H), "Taylor order")
    poly = [I]
    for k in range(order):
        poly.append(inner_sum(H[j] * poly[k-j] for j in range(min(len(H), k+1))) / (k+1))
    pnorm = [frobenius(a) for a in poly]
    margin = order+1 - sum(norms)
    check(margin > 0, "majorant denominator")
    err = (sum(c*sum(pnorm[order-j:]) for j, c in enumerate(norms))/margin).upper()
    check(err.is_finite(), "Taylor tail")
    return poly, err, sum(pnorm).upper()


def endpoint(poly, err, sign):
    n = poly[0].nrows()
    add = arb_mat(n, n, [arb(0, err)]*(n*n))
    return inner_sum(a if sign == 1 or i%2 == 0 else -a for i,a in enumerate(poly)) + add


def factorial2(i):
    return math.prod(range(i, 0, -2))


def legendre(poly):
    """Return coefficients in ordinary Legendre polynomials P_l."""
    for l in range(len(poly)):
        yield inner_sum(
            poly[k]*(arb((2*l+1)*math.factorial(k))/
                     (factorial2(k-l)*factorial2(k+l+1)))
            for k in range(l,len(poly),2))


def observation(U, bands, width):
    # Orthogonal row splitting is contiguous in the anchored basis.
    n = sum(bands)
    totals = [arb_mat(n,n) for _ in bands]
    for l, A in enumerate(legendre(U)):
        entries, begin = A.entries(), 0
        for j, rank in enumerate(bands):
            end = begin + rank*n
            part = arb_mat(rank, n, entries[begin:end])
            totals[j] += (part.transpose()*part)*(width/(2*l+1))
            begin = end
    return totals


def control(W, e, width):
    n = e.nrows()
    bulk, trace = arb_mat(n,n), arb_mat(n,n)
    for l, A in enumerate(legendre(W)):
        At = A.transpose()
        a = At*e
        bulk += (At*A)*(width/(2*l+1))
        trace += (a*a.transpose())*(width/(2*l+1))
    return bulk, trace


def panel(B, width, D, e, nu, bands=BANDS, order=ORDER):
    """One interval of optical length width. All Grams are upper in PSD order."""
    n = sum(bands)
    I = eye(n)
    H = centered(B, D, width/2)
    norms = [frobenius(a) for a in H]
    U, eu, su = solve(H, I, norms, order)
    W, ew, sw = solve([-a.transpose() for a in H], I, norms, order)
    right, leftT = endpoint(U, eu, 1), endpoint(W, ew, -1)
    left, rightT = leftT.transpose(), right.transpose()
    F = right*left
    err_o = I*(width*eu*(2*su+eu))
    err_c = I*(width*ew*(2*sw+ew))
    obs = observation(U, bands, width)
    O = tuple(leftT*(o+err_o)*left for o in obs)
    bulk, trace = control(W, e, width)
    e2 = (n-1)**2
    C = (right*(bulk+err_c)*rightT, right*(trace+err_c*e2)*rightT)

    # Integrate the norm bound on a triangle. A dissipative identity
    # supplies another estimate for the e-control on each band.
    beta = sum(frobenius(a) for a in B)
    triangle = width**2*(2+(2*beta*width).exp())/6
    spread = 2*(leftT*err_o*left).trace()
    cost = []
    for rank, o in zip(bands, O, strict=True):
        bulk_hs = rank*triangle
        lhs = width*rank - o.trace() + spread + 2*beta*bulk_hs
        check(lhs.upper() >= 0 and nu > 0, "dissipation")
        trace_hs = (e2*triangle).min(lhs/nu)
        cost.append((bulk_hs.upper(), trace_hs.upper()))
    return (F, O, C, tuple(cost)), max(eu, ew)


def join(early, late):
    """Compose adjacent actual evolutions, preserving separate upper Grams."""
    f, o, c, h = early
    g, p, d, k = late
    Ft, Gt = f.transpose(), g.transpose()
    return (g*f,
            tuple(a + Ft*b*f for a,b in zip(o,p,strict=True)),
            tuple(b + g*a*Gt for a,b in zip(c,d,strict=True)),
            tuple(tuple((h[i][j]+k[i][j]+(P*C).trace()).upper()
                        for j,C in enumerate(c)) for i,P in enumerate(p)))


# Packet format uses 18 bytes of signed midpoint and 8 bytes of
# unsigned radius, in units 2^-128. Conversion raises on overflow.
SIZE = (6*N*N+6)*26


def encode(x):
    v = x*(1 << FRACTION)
    m = int(v.mid().floor().unique_fmpz())
    r = int(v.rad().ceil().unique_fmpz())+1
    return m.to_bytes(18, "little", signed=True) + r.to_bytes(8, "little")


def decode(raw):
    m = int.from_bytes(raw[:18], "little", signed=True)
    r = int.from_bytes(raw[18:], "little")
    return arb((m,-FRACTION),(r,-FRACTION))


def pack(block):
    f, o, c, h = block
    return (b"".join(encode(x) for a in (f,*o,*c) for x in a.entries()) +
            b"".join(encode(x) for row in h for x in row))


def unpack(data):
    check(len(data) == SIZE, "block length")
    values = iter(decode(data[k:k+26]) for k in range(0,SIZE,26))
    f, a, b, c, u, v = [arb_mat(N,N,[next(values) for _ in range(N*N)]) for _ in range(6)]
    h = tuple((next(values), next(values)) for _ in BANDS)
    return f, (a,b,c), (u,v), h


def exact_nu(nu):
    return [list(map(int, x.man_exp())) for x in (nu.mid(), nu.rad())]


def temporal(path):
    x = np.load(path, mmap_mode="r", allow_pickle=False)
    check(x.ndim == 4 and x.shape[0] == PANELS and x.shape[2:] == (N,N)
          and x.shape[1] in (6,8) and x.dtype.str == "<f8", "time data format")
    return x


def compute(task):
    path, pair, block_index = task
    ctx.prec, ctx.threads = BITS, 1
    nu = arb(tuple(pair[0]),tuple(pair[1]))
    D, e = basis(nu)
    data = temporal(path)
    group = PANELS//BLOCKS
    items = []
    worst = arb(0)
    for j in range(group*block_index, group*(block_index+1)):
        source = data[j]
        check(np.isfinite(source).all(), "nonfinite coefficient")
        # tolist yields Python binary64. These convert exactly at BITS >= 53.
        result, err = panel([arb_mat(a.tolist()) for a in source],
                            2*arb.pi()/PANELS, D, e, nu)
        items.append(result)
        worst = max(worst,err)
    while len(items)>1:
        items = [join(items[i],items[i+1]) for i in range(0,len(items),2)]
    check(worst < arb((1,-95)), "panel tail guard")
    return block_index, pack(items[0]), int((worst*2**140).ceil().unique_fmpz())


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def build(path=DEFAULT_INPUT, nu=None, workers=12, output=DEFAULT_OUTPUT):
    if nu is None:
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"trial-independent"))
        import phase
        with ctx.workprec(352):
            nu = phase.run()[0]
    check(nu > arb(".1683") and nu < arb(".1684"), "RT scale")
    path, output = Path(path), Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    tmp = output.with_suffix(".part")
    shape = temporal(path).shape
    original = digest(path)
    pair = exact_nu(nu)
    tasks = [(path, pair, i) for i in range(BLOCKS)]
    worst = 0
    with mp.get_context("spawn").Pool(workers) as pool, tmp.open("wb") as f:
        for i,(ix,payload,err) in enumerate(pool.imap(compute,tasks)):
            check(ix == i and len(payload)==SIZE,"packet order or size")
            f.write(payload)
            worst = max(worst,err)
            if (i+1)%16 == 0:
                print(f"Integrated {i+1}/{BLOCKS} blocks",flush=True)
    check(path.stat().st_size>0 and digest(path)==original,"changed temporal data")
    check(tmp.stat().st_size == BLOCKS*SIZE,"incomplete evolution")
    meta = dict(temporal_sha256=original, shape=shape, bits=BITS, order=ORDER,
                blocks=BLOCKS, nu=pair, tail_ceil_2p140=worst,
                blocks_sha256=digest(tmp), python_flint=flint.__version__)
    tmp.replace(output)
    output.with_suffix(".json").write_text(json.dumps(meta,sort_keys=True,indent=2)+"\n")
    return read_blocks(output)


def read_blocks(path=DEFAULT_OUTPUT):
    path = Path(path)
    meta = json.loads(path.with_suffix(".json").read_text())
    check(path.stat().st_size == SIZE*BLOCKS and
          digest(path)==meta["blocks_sha256"], "evolution packet integrity")
    with path.open("rb") as f:
        for _ in range(BLOCKS):
            yield unpack(f.read(SIZE))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--workers",type=int,default=12)
    cli.add_argument("--input",type=Path,default=DEFAULT_INPUT)
    cli.add_argument("--output",type=Path,default=DEFAULT_OUTPUT)
    args = cli.parse_args()
    build(path=args.input,workers=args.workers,output=args.output)
    print(args.output.with_suffix(".json").read_text())
