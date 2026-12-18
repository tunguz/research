"""Exact order-zero peak calculation. Optional floating-point checks use rays.cpp."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import math
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
a, b = F(3,14), F(4,11)


def dot(A, B):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*B)) for r in A)


def transpose(A):
    return tuple(zip(*A))


def det(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]


def quadratic_check():
    # (u,epsilon) parametrize the additional sheet as in BRANCH_TOPOLOGY (11).
    p = 2*a*(1-a)
    dg = (-1,-F(1,28))
    dp = tuple(2*(1-3*a)*d+2*(1-2*a)*v for d,v in zip((1,F(3,28)), dg))
    dq = tuple(-b*(1-b)*(x/a+2*y/p) for x,y in zip(dg,dp))
    J = (dg,dq)
    assert det(J) == F(280,3993)
    inv = ((dq[1]/det(J),-dg[1]/det(J)),(-dq[0]/det(J),dg[0]/det(J)))
    assert dot(J,inv) == ((1,0),(0,1))
    H = dot(transpose(inv), dot(((11160240,196560),(196560,8221)),inv))
    assert F(11,2)*(1-a)*b*(1-b) == 1 and 11*b == 4
    M = ((a/(1-a),-a*(1-2*b)/(b*(1-b))), (0,b*(1-b)*168/(4+3*b)**2))
    assert M == ((F(3,11),-F(99,392)),(0,F(3,2)))
    N = dot(H,M)
    B = tuple(tuple(N[i][j]+N[j][i] for j in (0,1)) for i in (0,1))
    assert B[0][0] == F(946687056,275)
    assert det(B) == F(6015043395680319,400)
    M0 = ((a*(1-a),0),(0,b*(1-b)))
    N0 = dot(H,M0)
    B0 = tuple(tuple(N0[i][j]+N0[j][i] for j in (0,1)) for i in (0,1))
    assert B0[0][0] == F(53130396,25)
    assert det(B0) == F(6466679611502618079,3841600)
    assert (1-a)**2/4 < b < 1-b and 3*b>5*a
    print("Exact peak tests passed")
    print("det J =",det(J)," leading entry =",B[0][0]," determinant =",det(B))


def sample(jobs):
    from search import grid
    G,Q=grid()
    points=[(g,q) for g in G for q in Q]
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'probe'
        subprocess.run(['c++','-O3','-std=c++17','-ffp-contract=off',
                        str(HERE/'rays.cpp'),'-o',str(exe)],check=True)

        def run(chunk):
            lines = ''.join(f'{g} {q} 0\n' for g,q in chunk)
            result = subprocess.run([str(exe),'gradient'],input=lines,
                                    text=True,capture_output=True,check=True)
            rows = result.stdout.splitlines()
            assert len(rows) == len(chunk)
            out = []
            for (g,q),row in zip(chunk,rows):
                n,g0,q0,w,lo,K,phase,kerr,mid,dg,dq,dw,valid = map(float,row.split(','))
                assert (n,g0,q0,valid)==(0,g,q,1) and dw>0
                # Ratio -2 RF/(w F_w) is invariant under a change of residual
                # with nonzero derivative at the match.
                C=1-5.5*(1-g)*q*(1-q)
                D=3*(11*q-4)/(4+3*q)
                u=1-2*g*dg/(dw*w)
                v=1-2*q-2*q*(1-q)*dq/(dw*w)
                margin=-(C*u+D*v)/((g-float(a))**2+(q-float(b))**2)
                assert math.isfinite(margin)
                out.append((margin,g,q,K))
            return out

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows=[x for part in pool.map(run,[points[j::jobs] for j in range(jobs)]) for x in part]
    print("Floating-point diagnostics only, one selected match per ray")
    print("samples",len(rows),"nonpositive margins",sum(x[0]<=0 for x in rows))
    print("minimum margin, g, q, K",*min(rows))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample',action='store_true')
    parser.add_argument('--jobs',type=int,default=2,choices=range(1,17))
    args=parser.parse_args()
    quadratic_check()
    if args.sample:
        sample(args.jobs)
