"""Conditional Gram proposal generation. See loss.py for the integer replay."""
from functools import lru_cache
import argparse
from pathlib import Path
import json, gzip
import numpy as np
import cvxpy as cp
from scipy.sparse import csr_matrix
from loss import conditional_layout, indices, blocks, verify_conditional, forbidden


@lru_cache(maxsize=6)
def program(A,B):
    _,_,S,size,pairs,tri,_ = conditional_layout(A,B,set(),"A")
    def coefficients(v):
        t = np.zeros(size)
        for i,x in v:
            t[i] = x
        return t
    slots = np.array([coefficients(v) for v in S])
    eq = csr_matrix(np.array([np.outer(coefficients(a),coefficients(b)).reshape(-1)
                              for a,b in pairs]))
    common, orth, cons = [], [], []
    M = [cp.Variable((size,size),symmetric=True) for _ in range(sum(B))]
    for m in M:
        requirement = eq @ cp.reshape(m,(size*size,),order="C") == 0
        cons += [m >> 0,requirement]
        orth.append(requirement)
    totals = [sum(M[i] for i in g) for g in indices(B)]
    common = [t == totals[0] for t in totals[1:]]
    norm = totals[0][0,0] == 1
    obj = cp.Parameter((sum(A),sum(B)))
    p = cp.hstack([slots @ m[:,0:1] for m in M])
    prob = cp.Problem(cp.Minimize(cp.sum(cp.multiply(obj,p))), cons+common+[norm])
    return prob,obj,common,orth,norm,tri


def propose(A,B,Z):
    for side in (("A","B") if sum(A)-len(A) <= sum(B)-len(B) else ("B","A")):
        a,b,_,_,_,_,z = conditional_layout(A,B,Z,side)
        prob,obj,common,orth,norm,tri = program(tuple(a),tuple(b))
        target = np.zeros(obj.shape)
        target.reshape(-1)[list(z)] = 1
        obj.value = target
        try:
            prob.solve(solver="CLARABEL",max_threads=1,tol_gap_abs=1e-6,tol_gap_rel=1e-6,
                       tol_feas=1e-6)
        except cp.error.SolverError:
            continue
        if prob.value is None or prob.value < 1e-7:
            continue
        for den in (2**17,2**25):
            anchor = round(float(norm.dual_value)*den)
            c = [[round(float(eq.dual_value[i,j]+eq.dual_value[j,i])*den/2) for i,j in tri]
                 for eq in common]
            h = [[round(float(v)*den) for v in eq.dual_value] for eq in orth]
            rec = [side,den,anchor,c,h,0]
            M = np.array(list(blocks(A,B,Z,*rec)),dtype=float)
            rec[-1] = max(0,1+int(np.ceil(-np.min(np.linalg.eigvalsh(M))/2)))
            try:
                verify_conditional(A,B,Z,rec)
            except ValueError:
                continue
            return rec
    return None


def save(path, reports, first):
    covered = {(n,i) for n,i,_ in json.loads(gzip.decompress(first.read_bytes()))}
    archive = []
    for name in reports:
        for i,r in enumerate(json.loads(name.read_text())["records"]):
            if (name.name,i) in covered:
                continue
            m = r["mask"]
            A,B,z = m["alice"],m["bob"],forbidden(m)
            rec = propose(A,B,z)
            if rec:
                bound = verify_conditional(A,B,z,rec)
                archive.append([name.name,i,rec])
                print(name.stem,i,rec[0],str(bound),float(bound),flush=True)
            else:
                print(name.stem,i,"unresolved",flush=True)
    path.write_bytes(gzip.compress(json.dumps(archive,separators=(",",":")).encode(),mtime=0))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("reports",type=Path,nargs="+")
    opts=parser.parse_args()
    save(opts.output,opts.reports,opts.first)
