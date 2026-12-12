"""Discovery only. All bounds must pass loss.verify independently."""
import argparse
from functools import lru_cache
from pathlib import Path
import json
import gzip
import numpy as np
import cvxpy as cp
from scipy.sparse import coo_matrix
import loss


@lru_cache(maxsize=8)
def program(A, B):
    d, eq, cross = loss.forms(A,B)
    def array(rows):
        i,j,v = zip(*[(k,d*u+w,c) for k,r in enumerate(rows) for u,w,c in r])
        return coo_matrix((v,(i,j)), shape=(len(rows), d*d)).tocsr()
    M = cp.Variable((d,d),symmetric=True)
    v = cp.reshape(M,(d*d,),order="C")
    p = array(cross) @ v
    obj = cp.Parameter(len(cross))
    equality = array(eq) @ v == np.array([1]+[0]*(len(eq)-1))
    probability = p >= 0
    problem = cp.Problem(cp.Minimize(obj @ p),[equality,probability,M >> 0])
    return problem, obj, equality, probability


def propose(A,B,zeros):
    prob,obj,eq,ineq = program(tuple(A),tuple(B))
    mask = np.zeros(obj.shape)
    mask[list(zeros)] = 1.
    obj.value = mask
    try:
        prob.solve(solver="CLARABEL", max_threads=1, tol_gap_abs=2e-7, tol_gap_rel=2e-7)
    except cp.error.SolverError:
        return None
    if prob.value is None or prob.value < 1e-7:
        return None
    for D in (10**6,10**9):
        y = [round(float(t)*D) for t in eq.dual_value]
        z = [max(0, round(float(t)*D)) for t in ineq.dual_value]
        mat = np.array(loss.matrix(A,B,zeros,D,y,z,0),dtype=float)
        shift = max(0, 1+int(np.ceil(-np.linalg.eigvalsh(mat)[0]/2)))
        record = [D,y,z,shift]
        try:
            loss.verify(A,B,zeros,record)
        except ValueError:
            continue
        return record
    return None


def save(path, reports):
    archive = []
    for name in reports:
        source = json.loads(name.read_text())
        masks = [r["mask"] for r in source["records"]]
        for i, m in enumerate(masks):
            A,B = m["alice"],m["bob"]
            z = loss.forbidden(m)
            found = propose(A,B,z)
            if found:
                floor = loss.verify(A,B,z,found)
                print(name.stem,i,str(floor),float(floor),flush=True)
                archive.append([name.name,i,found])
            else:
                print(name.stem,i,"unresolved",flush=True)
    path.write_bytes(gzip.compress(json.dumps(archive,separators=(",",":")).encode(),mtime=0))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("reports",type=Path,nargs="+")
    a=p.parse_args()
    save(a.output,a.reports)
