#!/usr/bin/env python3
"""Fit new all-state word cuts for a dyadic cell. Discovery needs NumPy and SciPy."""
import argparse
from fractions import Fraction
import gzip
from itertools import combinations, product
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog

# The original interval kernel imported by verify.py expects no command-line arguments.
arguments = sys.argv[1:]
sys.argv[:] = sys.argv[:1]
from verify import PROJECT, WIDTHS, WORDS, box_for, verify

OLD = PROJECT / "round13/order5_h51"
EYES = np.eye(3)
PAIRS = tuple(combinations(range(3), 2))
SLOTS = np.asarray(WORDS)+3*np.arange(6)


def matrix(h):
    H = np.diag(h[:3]).astype(complex)
    for u, (i, j) in enumerate(PAIRS):
        H[i,j] = complex(*h[3+2*u:5+2*u])
        H[j,i] = H[i,j].conjugate()
    return H


def entries(H):
    return [*H.diagonal().real, *[x for i,j in PAIRS for x in (H[i,j].real,H[i,j].imag)]]


def projector(v):
    result = [abs(v)**2]
    for i,j in PAIRS:
        z = v[...,i]*v[...,j].conj()
        result.append(2*np.stack((z.real,z.imag),axis=-1))
    return np.concatenate(result,axis=-1)


def rays(t, sign):
    (a,A),(b,B),(c,C),(d,E) = [((1-x*x)/(1+x*x), 2*x/(1+x*x)) for x in t]
    phase = sign*d+1j*E
    U = np.array([[-c*A*phase-C*B*a, c*a*phase-C*B*A, C*b],
                  [b*a,b*A,B],
                  [C*A*phase-c*B*a, -C*a*phase-c*B*A,c*b]])
    return np.vstack([EYES,*[(U*np.exp(2j*np.pi*k*np.arange(3)[:,None]/5)).T for k in range(5)]])


def training_cuts(bounds, sign, directions):
    corners = np.array([rays(t,sign) for t in product(*bounds)])
    frames = np.array([[corners[:,3*(i//3)+k] for k in range(3) if k!=i%3]
                       for i in range(18)]).transpose(2,0,3,1)
    lines = np.cross(corners[:,:,None],corners[:,None,:]).conj().reshape(16,324,3)
    width = sum((a-b)**2 for a,b in bounds)/8
    cuts, words = [], []
    z = np.exp(2j*np.pi*np.arange(3)/5)
    for chunk in np.array_split(directions,max(1,len(directions)//40)):
        for shift in range(5):
            rotated = chunk*z[None,:,None]**shift*z[None,None,:].conj()**shift
            compressed = frames.conj().swapaxes(-2,-1)[None,...]@rotated[:,None,None,:,:]@frames[None,...]
            low = np.linalg.eigvalsh(compressed)[...,0].min(axis=1).reshape(-1,6,3)
            words.extend(low.argmax(axis=2))
            shift_lower = low.max(axis=2).min(axis=1)-24*width-2e-6
            cuts.extend(rotated-shift_lower[:,None,None]*EYES)
    return np.array(cuts), np.array(words), frames, lines, width


def fit_edge(a,b,cuts,frames,lines,width):
    s,t = set(SLOTS[a]),set(SLOTS[b])
    plane_ids = sorted(s&t)
    line_ids = [i*18+j for i in s-t for j in t-s]
    L = lines[:,line_ids].reshape(-1,3)
    ns = (abs(L)**2).sum(axis=1)
    if np.min(ns,initial=1)<1e-8:
        return
    projs = projector(L)/ns[:,None]
    V = frames[:,plane_ids].reshape(-1,3,2)
    packed = np.asarray([entries(h) for h in cuts])
    initial = [*projs[:len(line_ids)], *[x for v in V[:len(plane_ids)] for x in projector(v.T)]]
    rows = [p@packed.T for p in initial]
    n = len(cuts)
    for _ in range(25):
        sol = linprog([0.]*n+[-1.], A_ub=np.column_stack((rows,np.ones(len(rows)))),
                      b_ub=np.zeros(len(rows)),A_eq=[[1.]*n+[0.]],b_eq=[1.],bounds=(0,None),method="highs")
        if not sol.success or sol.x[-1]<1e-5:
            return
        lam = sol.x[:-1]
        target = -np.einsum("i,ijk->jk",lam,cuts)
        norm = np.linalg.norm(target)
        lo = projs@entries(target)-80*norm*width/ns
        eig, vectors = np.linalg.eigh(V.conj().swapaxes(-1,-2)@target@V)
        plane_lo = eig[:,0]-24*norm*width
        if min(np.min(lo,initial=1),np.min(plane_lo,initial=1))>6e-6:
            return [(int(i),round(float(lam[i])*10**8)) for i in np.nonzero(lam>1e-7)[0]]
        direction = np.real(np.einsum("ij,nji->n",target,cuts))/max(norm,1e-12)
        for j in np.argsort(lo)[:3]:
            if lo[j]<1e-5:
                rows.append(projs[j]@packed.T-80*width/ns[j]*direction)
        for j in np.argsort(plane_lo)[:3]:
            if plane_lo[j]<1e-5:
                v = V[j]@vectors[j,:,0]
                rows.append(projector(v)@packed.T-24*width*direction)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference",type=int,help="CKM scan index with a round-thirteen clique bundle")
    parser.add_argument("depth",type=int)
    parser.add_argument("output",type=Path,help="destination for the verified JSON certificate")
    parser.add_argument("--offset",type=int,nargs=4,default=(0,0,0,0))
    args = parser.parse_args(arguments)
    inputs = json.loads((OLD/"points/inputs.json").read_text())
    docs = json.loads(gzip.decompress((OLD/"boxes/allstate_tubes.json.gz").read_bytes()))
    by_label = {r["label"]:r for r in inputs}
    docs = {by_label[d["label"]]["index"]:d for d in docs if by_label[d["label"]]["unitary"]["kind"]=="ckm"}
    rows = {r["index"]:r for r in inputs}
    def coordinates(k):
        return [Fraction(x) for x in rows[k]["unitary"]["half_angle_fractions"]]
    ref = args.reference
    if ref not in docs:
        parser.error("reference has no round-thirteen CKM clique bundle")
    sign = rows[ref]["unitary"]["sc"]
    index = []
    for a,(x,w,offset) in enumerate(zip(coordinates(ref), WIDTHS,args.offset)):
        blocks = 1<<((args.depth+3-a)//4)
        index.append(max(0,min(blocks-1,int(x*blocks/w)+offset)))
    bounds = [(float(a),float(b)) for a,b in box_for(index,args.depth)]
    mid = np.array([(a+b)/2 for a,b in bounds])
    near = sorted(docs,key=lambda k:np.linalg.norm(np.asarray(coordinates(k),float)-mid)+(rows[k]["unitary"]["sc"]!=sign))
    directions = np.array([matrix(h) for k in near[:3] for b in docs[k]["bundles"] for h in b["forms"][1:]])
    directions -= np.trace(directions,axis1=1,axis2=2)[:,None,None]*EYES/3
    directions /= np.maximum(1e-13,np.linalg.norm(directions,axis=(1,2)))[:,None,None]
    _,unique = np.unique(directions.reshape(-1,9).round(5),axis=0,return_index=True)
    cuts,words,frames,lines,width = training_cuts(bounds,sign,directions[unique])
    record = next(x for x in json.loads((OLD/"points/graph_maxima.json").read_text())
                  if x["index"]==ref and x["marginal"]!="fresh")
    candidate = list(dict.fromkeys(docs[ref]["eight_words"]+record["clique"]))
    cache = {}
    for order in (candidate,candidate[::-1],*[np.random.default_rng(i+418).permutation(candidate) for i in range(5)]):
        clique = []
        for v in map(int,order):
            for other in clique:
                key = tuple(sorted((v,other)))
                if key not in cache:
                    cache[key] = fit_edge(*key,cuts,frames,lines,width)
                if not cache[key]:
                    break
            else:
                clique.append(v)
            if len(clique)==8:
                used, mixtures = {}, []
                for a,b in combinations(clique,2):
                    mixture = []
                    for i,weight in cache[tuple(sorted((a,b)))]:
                        mixture.append([used.setdefault(i,len(used)),weight])
                    mixtures.append(mixture)
                pool = [[words[i].tolist(),np.rint(np.asarray(entries(cuts[i]))*10**8).astype(int).tolist()] for i in used]
                result = dict(depth=args.depth,index=index,sign=sign,label=ref,words=clique,cuts=pool,mixtures=mixtures)
                verify(result)
                args.output.write_text(json.dumps(result,separators=(",",":"))+"\n")
                print("Wrote an exact eight-word clique certificate.")
                return
    print("No certificate found at the requested depth and offset.")


if __name__=="__main__":
    main()
