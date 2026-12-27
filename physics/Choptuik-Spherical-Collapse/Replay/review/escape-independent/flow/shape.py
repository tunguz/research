"""Power coefficient enclosure via five-point remainder arithmetic."""
from fractions import Fraction as Q
from itertools import zip_longest
from hashlib import sha256
from pathlib import Path
import json,gzip,sys
from nodes import HERE,TMP,check
from shape_nodes import BITS,path
from everywhere import product,profile,wave,multiply
from prices import up

h=Q(1,2**27)
grid=10**70
T=Q('3.63e-6')
stencil=[(0,0,24,0,0),(2,-16,0,16,-2),(-1,16,-30,16,-1),(-2,4,0,-4,2),(1,-4,6,-4,1)]
DEN=24*(1<<164)


def read(j):
    raw=[gzip.decompress((TMP/path(j,i)).read_bytes()) for i in range(-2,3)]
    return [json.loads(x) for x in raw],[sha256(x).hexdigest() for x in raw]


def at(row,a):
    x,y,z,u,v=row
    return (24*z,2*(x-v)+16*(u-y),16*(y+u)-x-v-30*z,2*(v-x)+4*(y-u),x+v+6*z-4*(y+u))[a]


def lift(data):
    mass=[[0]*5 for _ in range(8)]
    faces=[[[[0]*273 for _ in range(5)] for _ in range(2)] for _ in range(2)]
    for f,group in enumerate(zip(*data,strict=True)):
        for k,rows in enumerate(zip(*group,strict=True)):
            axis=[0]*5
            for j,(x,y,z,u,v) in enumerate(zip_longest(*rows,fillvalue=0)):
                line=(24*z,2*(x-v)+16*(u-y),16*(y+u)-x-v-30*z,2*(v-x)+4*(y-u),x+v+6*z-4*(y+u))
                for a,value in enumerate(line):
                    mass[f][a]+=abs(value)
                    if f==0:axis[a]+=(-1)**j*value
                    if f<2:
                        faces[0][f][a][j]+=(-1)**k*value
                        faces[1][f][a][j]+=value
            for a,q in enumerate(axis):mass[7][a]+=abs(q)
    return [[Q(x<< (27*j),DEN) for j,x in enumerate(row)]for row in mass],faces


def terms(v):
    l,m,w,k,n,g,d,c=v
    o=Q(1)
    # multipliers for integrated Q, G, D charges
    return [[],[(o,l,w)],[(o,k,k,n),(Q(1,2),k,w)],[(o,k,n,n,l,g)],
            [(o,k,k,d),(Q(2,3),k,k,l,g,n,n)],[(o,c,l,d)],[(2*o,c,l,l,n,n,n,k,g),(3*o,c,l,l,n,d)]]


def tail(v):
    for products in terms(v):
        poly=[Q(0)]*33
        for weight,*factors in products:
            for j,x in enumerate(product(*factors)):
                poly[j]+=weight*x
        yield poly


def residual(values,v):
    # X^5=5X^3-4X at the five integer nodes. Signed interpolation coefficients.
    rem=[[int(j==k) for k in range(5)]for j in range(5)]
    for j in range(5,33):rem.append([5*x-4*y for x,y in zip(rem[j-2],rem[j-4])])
    rows=[]
    for i,p in enumerate(tail(v)):
        d=[]
        for k in range(5):
            mid=sum(abs(a)*v0[i] for a,v0 in zip(stencil[k],values))/24/h**k
            d.append(mid+sum(p[j]*abs(rem[j][k])*h**(j-k) for j in range(5,33)))
        d[2]=sum(d[j]*T**(j-2) for j in range(2,5))+sum(p[j]*T**(j-2) for j in range(5,33))
        rows.append(d[:3])
    return rows


def zero():
    f=profile('ray_initial');v=profile('refined_mode');q=profile('quadratic_profile')
    frame=[[[0]*273 for _ in range(5)]for _ in range(2)]
    frame[0][0][0]=DEN
    for a,(row,d) in enumerate(((f['rt_w'],1<<200),(wave(v['n_chebyshev']),v['denominator']),
                     (wave(q['n_chebyshev']),1<<q['bits']))):
        for j,x in enumerate(row):frame[1][a][j]=x*Q(DEN,d)*h**a
    return frame


def make(folder,partial=False):
    stream=[json.loads(row)for row in (folder/'stencil.ndjson').open() if row.endswith('\n')]
    check(partial or len(stream)==645,'shape coverage')
    results=[]
    parent=zero()
    for j in range(len(stream)//5):
        data,ids=read(j)
        nodes=[]
        for k,sha in enumerate(ids):
            record=stream[5*j+k]
            check(record[:5]==[path(j,k-2),250,1,1,sha],'raw shape')
            nodes.append([Q(t,2<<BITS) for t in record[5:]])
        v,(left,right)=lift(data)
        errors=residual(nodes,v)
        for old,new in zip(parent,left,strict=True):
            e=[sum(abs(x-y) for x,y in zip(a,b,strict=True))/Q(DEN)/h**i
               for i,(a,b) in enumerate(zip(old,new,strict=True))]
            errors.append([e[0],e[1],sum(e[k]*T**(k-2) for k in range(2,5))])
        parent=right
        results.append(dict(raw=ids,mass=[[up(c*grid) for c in row] for row in v],
                           errors=[[up(c*grid)for c in row]for row in errors]))
        if j in (0,1,128):print(j,[[float(t)for t in row] for row in errors],flush=True)
    print(len(results),flush=True)
    (folder/'coeff.json').write_text(json.dumps(results,separators=(',',':'))+'\n')


if __name__=='__main__':
    make(Path(sys.argv[1]),'--partial' in sys.argv)
