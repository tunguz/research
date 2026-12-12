"""Optional SDP discovery. The published replay needs only the Python standard library."""
from pathlib import Path
import gzip
import json
import numpy as np
import cvxpy as cp
from chart import PAIRS, WORDS, rays, root_controls, subdivide, validate_dual


def bilinear(x,y):
    return np.array([x[:,i]*y[:,j]+(i!=j)*x[:,j]*y[:,i] for i,j in PAIRS]).T


def compression_rows(vectors):
    r = np.array(vectors,dtype=float)
    r /= np.linalg.norm(r,axis=1)[:,None]
    aux = np.eye(3)[np.argmin(abs(r),axis=1)]
    u = np.cross(r,aux)
    u /= np.linalg.norm(u,axis=1)[:,None]
    v = np.cross(r,u)
    return bilinear(u,u),bilinear(v,v),bilinear(u,v)


def model():
    x = cp.Variable((len(WORDS),6))
    gap = cp.Variable()
    params = [cp.Parameter((10,6)) for _ in range(3)]
    wi,ri = zip(*[(i,r) for i,word in enumerate(WORDS) for r in word])
    aa,bb,ab = [cp.sum(cp.multiply(p[list(ri)],x[list(wi)]),axis=1) for p in params]
    cons = [cp.SOC(aa+bb-2*gap,cp.vstack((aa-bb,2*ab)),axis=0), x<=1, x>=-1,
            cp.sum(x,axis=0)==-gap*np.array([1,0,0,1,0,1])]
    prob = cp.Problem(cp.Maximize(gap),cons)

    def solve(a,b):
        for p,vals in zip(params,compression_rows(rays(a,b))):
            p.value = vals
        prob.solve(solver="CLARABEL",max_threads=1)
        if x.value is None or gap.value < .0001:
            raise RuntimeError(f"No usable separator at {(a,b)}")
        return np.rint(x.value * 10000).astype(int).tolist()

    return solve


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    records=[]
    cells=[]
    solve=model()
    def visit(depth,i,j,controls,parent):
        if parent is not None and validate_dual(controls,records[parent]):
            cells.append((depth,i,j,parent))
            return
        cert=solve((i+.5)/2**depth,(j+.5)/2**depth)
        ident=len(records)
        records.append(cert)
        if validate_dual(controls,cert):
            cells.append((depth,i,j,ident))
            return
        if depth==10:
            raise RuntimeError(f"Depth limit at {(depth,i,j)}")
        for di,dj,sub in subdivide(controls):
            visit(depth+1,2*i+di,2*j+dj,sub,ident)
    visit(0,0,0,root_controls(),None)
    used=sorted({k for _,_,_,k in cells})
    index={k:i for i,k in enumerate(used)}
    doc={"duals":[records[k] for k in used],
         "cells":[[d,i,j,index[k]] for d,i,j,k in cells]}
    args.output.write_bytes(gzip.compress(json.dumps(doc,separators=(",",":")).encode(),mtime=0))
    print(len(cells),len(used),max(c[0] for c in cells))


if __name__=="__main__":
    main()
