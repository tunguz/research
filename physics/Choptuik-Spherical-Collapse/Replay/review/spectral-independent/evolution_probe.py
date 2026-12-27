"""Separate chronological and reversed forced-equation probes of evolution blocks.

These tests supplement, and are not premises of, the matrix certificate. They
use one signed vector per direction per block, a local defect estimate, and
exact power moments. Run after evolution.py.
"""
import argparse
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys

import numpy as np
from flint import arb, arb_mat, ctx
import evolution as E

ORDER = 34


def norm(a):
    return sum(z*z for z in a.entries()).abs_upper().sqrt().upper()


def probe(k, seed):
    return arb_mat(81,1,[arb(((k+seed*j)%31)-15)/128 for j in range(81)])


def local(H, q, parts, width, moments):
    # Arbitrarily truncating the chronological polynomial solution leaves
    # exactly the high-degree coefficients of -HY as its defect.
    powers = [q]
    order = ORDER
    n = len(H)
    r = arb(0)
    for i in range(order+n):
        term = sum((H[j]*powers[i-j] for j in range(max(0,i-order),min(i+1,n))),
                   arb_mat(81,1))/(i+1)
        if i<order:
            powers.append(term)
        else:
            r += norm(term)
    error = (sum(norm(a) for a in H).exp()*r).upper()
    vec = sum(powers,arb_mat(81,1))+arb_mat(81,1,[arb(0,error)]*81)
    S = sum(norm(p) for p in powers)
    radii = width*error*(2*S+error)
    Y = arb_mat(order+1,81,[z for v in powers for z in v.entries()])
    cost = []
    for P, bound in parts:
        Yp = Y*P
        # tr(Yp^T M Yp) with M the monomial Hilbert matrix.
        cost.append(width*(Yp.transpose()*moments*Yp).trace()+arb(0,bound*radii))
    return vec,cost,error


def job(task):
    block, nu_pair, path, data = task
    ctx.prec,ctx.threads = 208,1
    nu = arb(tuple(nu_pair[0]),tuple(nu_pair[1]))
    F,O,C,_ = E.unpack(data)
    source = E.temporal(path)
    width = arb.pi()/1024
    I = E.eye(81)
    e = arb_mat(81,1,[0]+[arb(j).sqrt() for j in range(1,160,2)])
    D = arb_mat(81,81)
    for i in range(1,81):
        for j in range(i,81):
            D[i,j] = -nu*(i if i==j else arb((2*i-1)*(2*j-1)).sqrt())
    observations = []
    for start,stop in ((0,49),(49,65),(65,81)):
        P = arb_mat(81,stop-start)
        for i in range(start,stop):
            P[i,i-start] = 1
        observations.append((P,1))
    controls = [(I,1),(e,6400)]
    moments = arb_mat(ORDER+1,ORDER+1,[arb(1)/(i+j+1)
                      for i in range(ORDER+1) for j in range(ORDER+1)])
    peak_error, peak_diff = arb(0),arb(0)
    for reverse, channels, spectra, seed in [(False,observations,O,7),(True,controls,C,13)]:
        origin = probe(block,seed)
        q = origin
        norms = [0]*len(channels)
        for i in range(8):
            j = 8*block+(7-i if reverse else i)
            # Decode the exact dyadic lattice as integers here.
            zz = source[j]*(1 << 42)
            E.check(np.abs(zz).max()<2**53,"dyadic range")
            ints = zz.astype(np.int64)
            E.check(np.array_equal(zz,ints),"off lattice")
            H = [arb_mat(a.tolist())*(width/(1<<42)) for a in ints]
            H[0] += D*width
            if reverse:
                H = [sum((H[k].transpose()*((-1)**l*math.comb(k,l))
                          for k in range(l,len(H))),arb_mat(81,81)) for l in range(len(H))]
            q, cost, err = local(H,q,channels,width,moments)
            peak_error = max(peak_error,err)
            norms = [a+b for a,b in zip(norms,cost,strict=True)]
        ref = F.transpose() if reverse else F
        E.check((ref*origin).overlaps(q),"endpoint mismatch")
        for d,G in zip(norms,spectra,strict=True):
            v = (origin.transpose()*G*origin)[0,0]
            E.check(d.lower()<=v.upper(),"Gram upper contradicted")
            peak_diff = max(peak_diff,abs(d-v).upper())
    E.check(peak_error<arb('1e-35') and peak_diff<arb('1e-22'),"wide probe")
    return block, int((peak_error*2**200).ceil().unique_fmpz()),int((peak_diff*2**140).ceil().unique_fmpz())


def run(folder, workers, blocks):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"trial-independent"))
    import phase
    ctx.prec = 352
    nu = E.exact_nu(phase.run()[0])
    src, packet = folder/"temporal.npy",folder/"blocks.bin"
    meta = json.loads(packet.with_suffix(".json").read_text())
    E.check(E.digest(packet)==meta["blocks_sha256"] and E.digest(src)==meta["temporal_sha256"],
            "probe input mismatch")

    def tasks(f):
        for i in blocks:
            f.seek(i*E.SIZE)
            yield i, nu, src, f.read(E.SIZE)

    with packet.open("rb") as f, mp.get_context("spawn").Pool(workers) as pool:
        rows = list(pool.imap(job,tasks(f)))
    E.check([row[0] for row in rows]==blocks,"incomplete probes")
    return dict(blocks=len(blocks),order=ORDER,bits=208,
                blocks_sha256=meta["blocks_sha256"],
                max_endpoint_error_ceil_2p200=max(row[1] for row in rows),
                max_gram_diff_ceil_2p140=max(row[2] for row in rows))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--folder",type=Path,default=E.DIR)
    cli.add_argument("--workers",type=int,default=8)
    args = cli.parse_args()
    print(json.dumps(run(args.folder,args.workers,list(range(256))),indent=2))
