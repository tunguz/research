"""Unsigned comparison on affine characteristics, using outward integer arithmetic."""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import numpy as np

from boxes import enclose, require, GRID

BITS = 212
S = 1 << BITS
WEIGHT = 1 << 14
HERE = Path(__file__).resolve().parent
# Launch ceilings for the discrepancy of the REAL and UNSCALED
# FIRST coefficients of the initial raw M polynomial against the prescribed wave.
LIMITS = dict(launch_base='1.2e-35', launch_base_y='2.8e-32',
              launch_tangent='1.12e-28', launch_tangent_y='1.59e-25')


def ceil(x, d):
    return (x+d-1)//d


def mul(a,b):
    return (a*b + S-1) >> BITS


def div(a,b):
    return ceil(a*S,b)


def exp_upper(a):
    # exp(a) <= (1 - a / 65536)^(-65536)
    denom = (S << 16) - a
    require(np.all(denom > 0), "exponential argument")
    u = div(S << 16,denom)
    for _ in range(16):
        u = mul(u,u)
    return u


@dataclass
class Pair:
    """Positive bounds for proposal norm and true-minus-proposal norm."""
    v: object
    e: object

    def __add__(self, other):
        return Pair(self.v + other.v, self.e + other.e)

    def __mul__(self, other):
        return Pair(mul(self.v,other.v),
                    mul(self.v,other.e)+mul(self.e,other.v+other.e))

    def __rmul__(self, k):
        return Pair(k*self.v,k*self.e)

    def inv(self, floor):
        return Pair(div(S,floor), div(div(self.e,floor),floor-self.e))


def extra(r):
    # A signed term present only on the proposal side.
    return Pair(r,r)


class Mesh:
    def __init__(self,n):
        require(32 <= n <= 8192 and n & (n-1)==0, "mesh")
        self.n = n
        idx = np.arange(n, dtype=np.int64)
        self.y = np.array([(i+1)*(S//n) for i in range(n)], dtype=object)
        self.moments = []
        for j in (1,2,3):
            edges = np.array([i**j for i in range(n+1)], dtype=object)
            self.moments.append((np.diff(edges), j*edges[1:]))
        self.start = idx
        # Origin of a backward characteristic, h=1/250.
        self.end = idx + (n-idx)*499//125000
        self.last = idx + ceil(n-idx-1,250)

    def avg(self,j,x):
        weights, denom = self.moments[j]
        a = ceil(np.cumsum(x*weights, dtype=object),denom)
        return np.maximum(np.concatenate((a[:1],a[:-1])),a)

    def cover(self,a,endpoint=False):
        lo = self.end if endpoint else self.start
        out = a[lo]
        for k in range(1,int((self.last-lo).max())+1):
            out = np.maximum(out, a[np.minimum(lo+k,self.last)])
        return out


def vector(a):
    return np.array(a,dtype=object)


def launch_values():
    vals = [sum(Fraction(LIMITS['launch_'+name+suffix]) / w
                for name, w in [('base',1), ('tangent',WEIGHT)])
            for suffix in ('','_y')]
    return [ceil(v.numerator*S, v.denominator) for v in vals]


class Slab:
    def __init__(self,grid,boxes,record,scale):
        self.grid = grid
        self.r = {k:ceil((v*WEIGHT+record['tangent'][k])*S, WEIGHT*scale)
                  for k,v in record['base'].items()}
        self.floor = []
        self.deriv = []
        self.norm = []
        for lo,hi,tan,base_y,tan_y in boxes:
            t = tan*(S//(GRID*WEIGHT))
            self.floor.append(vector(lo)*(S//GRID)-t)
            self.deriv.append(base_y*(S//GRID)+tan_y*(S//(GRID*WEIGHT)))
            self.norm.append(np.maximum(-vector(lo),vector(hi))*(S//GRID)+t)
        self.a = self.floor[0]
        self.b = self.floor[3]
        require(min(self.a) > self.r['jL'] and min(self.b) > 0, 'density floor')

    def jump(self,z,m,Z,M):
        r = self.r
        b = self.a-r['jL']
        z = z+div(r['jL'],b)
        m = m+r['jM']
        floor = min(b)
        Z += div(r['jLy'],floor)+mul(self.deriv[0],div(div(r['jL'],floor),floor))
        return z,m,Z,M+r['jMy']

    def evaluate(self,z,m):
        # T is an upper envelope for one complete space-time slab.
        l0,_,w0,k0,n0,g0,d0 = self.norm
        r = self.r
        y = self.grid.y
        H = self.grid.avg
        require(max(z)<S, 'log envelope')
        l = Pair(l0,mul(l0,div(z,S-z)))
        k = Pair(k0,H(0,l.e)+r['K'])
        ll, kk = self.a-l.e, self.b-k.e
        require(min(ll)>0 and min(kk)>0,'reciprocal')
        w = Pair(w0,div(m+mul(w0,l.e)+r['W'],ll))
        den = (k*k).e
        n = Pair(n0,div(div(H(1,(k*w).e)+ceil(r['N'],2)+mul(n0,den),kk),kk))
        density = k*l*n*n
        f2 = 2*mul(y,y)
        gain = exp_upper(mul(f2,H(1,density.v+density.e)))
        g = Pair(g0,mul(gain,r['axis']+mul(y,r['G'])+mul(f2,H(1,mul(g0,density.e)))))
        flux = density*k*g
        d = Pair(d0,div(div(2*mul(y,H(2,flux.e))+ceil(r['D'],2)+mul(d0,den),kk),kk))
        c = Pair(l.v[0],l.e[0])
        F = n*(2*Pair(y,0)*k*g*n*n+3*d)
        dz = (c*d).e+div(r['L'],self.a)
        dm = (c*l*l*F).e+r['M']
        return dz,dm,(l,k,w,n,g,d,c,F,flux)

    def derivatives(self,fields,Z,M):
        l,k,w,n,g,d,c,F,flux = fields
        y = Pair(self.grid.y,0)
        H = self.grid.avg
        r = self.r
        inv = k.inv(self.b)
        A = l + extra(r['K'])
        X = Pair(2*H(2,flux.v),2*H(2,flux.e)) + extra(ceil(r['Dy'],3))
        B0 = ceil(r['D'],2)
        d_y = (2*l*g*n*n + 2*A*X*inv*inv*inv + extra(r['Dy'])*inv*inv
               + 2*extra(mul(self.deriv[3],B0))*inv*inv*inv)
        yn_y = (w+2*A*n+extra(r['N'])*inv)*inv
        g_y = 2*y*l*k*n*n*g+extra(r['G'])
        F_y = (2*A*n*n*n*g + (6*k*n*n*g + 3*X*inv*inv)*yn_y
               + 2*y*k*n*n*n*g_y + 3*d_y*n
               + 3*extra(mul(B0,self.deriv[4]))*inv*inv)
        a = min(self.a)
        l_y = self.deriv[0]
        cost = div(r['Ly'],a)+mul(l_y,div(div(r['L'],a),a))
        Z += ceil(max((c*d_y).e)+cost,250)
        delta = (c*l*l*F_y + 2*Pair(div(l_y,a),Z)*c*l*l*F).e
        M += ceil(max(delta)+r['My'],250)
        slope = (l*Pair(div(l_y,a),Z)).e
        return Z,M,max(slope)


def certify(data, n=1024, verbose=False):
    """Recheck all boxes. All accepted inequalities are over Python integers."""
    mesh = Mesh(n)
    require(data['scale']==10**70 and len(data['slabs'])==129,'defect inventory')
    initial,M = launch_values()
    z,m,Z = vector([0]*n),vector([initial]*n),0
    results = []
    for i,row in enumerate(data['slabs']):
        require(i==row['i'] and len(row['hashes'])==5, 'slab order')
        require(row['previous_hashes']==(data['slabs'][i-1]['hashes'] if i else None),
                'disconnected face')
        require(all(type(e) is int and e>=0 for key in ('base','tangent')
                    for e in row[key].values()), 'defect signs')
        cell = Slab(mesh,enclose(i,n,row['hashes']),row,data['scale'])
        z,m,Z,M = cell.jump(z,m,Z,M)
        start = vector([mesh.cover(z,True),mesh.cover(m,True)])
        swept = vector([mesh.cover(z),mesh.cover(m)])
        tube = swept
        for attempt in range(1,51):
            dz,dm,fields = cell.evaluate(*tube)
            change = ceil(vector([mesh.cover(dz),mesh.cover(dm)]),250)
            required = swept+change
            slack = int(np.min(tube-required))
            if slack>0:
                break
            tube = required+ceil(required,2000)+1
        else:
            raise ArithmeticError(('inclusion',i))
        z,m = start+change
        Z,M,Vy = cell.derivatives(fields,Z,M)
        values = [int(x)*WEIGHT for x in (max(fields[0].e), max(tube[1]), Vy, M)]
        results.append(dict(i=i, strict_slack=slack, evaluations=attempt,
                            unscaled=values, log_cap=max(tube[0]), m_cap=max(tube[1])))
        if verbose and (i%10==0 or i==128):
            print(i,attempt,*['%.5e'%(x/S) for x in values],flush=True)
    return dict(grid=n, denominator=S, tangent_weight_denominator=WEIGHT,
                launch_limits=LIMITS, order=['V','U','V_eta','U_eta'], slabs=results)


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--defects',type=Path,required=True)
    ap.add_argument('--grid',type=int,default=1024)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    raw=args.defects.read_bytes()
    report=certify(json.loads(raw),args.grid,True)
    report['defects_sha256']=hashlib.sha256(raw).hexdigest()
    args.output.write_text(json.dumps(report,indent=2)+'\n')
