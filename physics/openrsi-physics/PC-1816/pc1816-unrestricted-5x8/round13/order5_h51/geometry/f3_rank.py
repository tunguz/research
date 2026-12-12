"""Exact rank certificates in Z[zeta_60] for sparse, boundary primal witnesses."""
from functools import lru_cache
from itertools import combinations
from math import gcd
from f3_geometry import COEFF, H0_ROWS, target

# Proth prime. It exceeds the Hadamard bound in PROOF.md for both geometries.
P=15*2**229+1
U=1583520690917705752107768957627961605574186452819082130036390834152150

def check_prime():
    if not (15<2**229 and pow(7,(P-1)//2,P)==P-1 and P>10**20*10000**8 and pow(U,60,P)==1
            and all(pow(U,60//q,P)!=1 for q in (2,3,5))):
        raise ValueError("failed prime or primitive-root proof")

def subcross(v,w):
    return tuple((v[i]*w[j]-v[j]*w[i])%P for i,j in ((1,2),(2,0),(0,1)))

def mod_atoms(u,point):
    ii=pow(u,15,P)
    rt3=(pow(u,5,P)+pow(u,55,P))%P
    v=[tuple(int(i==j) for i in range(3)) for j in range(3)]
    if point=="F3":
        v += [(1,pow(u,4*j,P),pow(u,8*j,P)) for j in range(15)]
    else:
        v += [tuple(H0_ROWS[r][j]*pow(u,12*r*k,P)%P for r in range(3)) for k in range(5) for j in range(3)]
    return ii,rt3,v

@lru_cache(None)
def modular_columns(k,point):
    # Compute +/- embeddings together for complex conjugation in projectors.
    ii,rt3,r=mod_atoms(pow(U,k,P),point)
    _,_,rbar=mod_atoms(pow(U,-k,P),point)
    lines=[subcross(rbar[i],rbar[j]) for i,j in combinations(range(18),2)]
    lb=[subcross(r[i],r[j]) for i,j in combinations(range(18),2)]
    for j in range(18):
        e=r[1 if j==0 else 0]
        v=subcross(rbar[j],e);vb=subcross(r[j],e)
        w=subcross(rbar[j],vb);wb=subcross(r[j],v)
        scale=1 if j<3 else (rt3 if point=="F3" else 3)
        for d,a,b in COEFF:
            lines.append(tuple((d*scale*x+(a+b*ii)*y)%P for x,y in zip(v,w)))
            lb.append(tuple((d*scale*x+(a-b*ii)*y)%P for x,y in zip(vb,wb)))
    cols=[]
    for v,w in zip(lines,lb):
        c=[2*x*y%P for x,y in zip(v,w)]
        for i,j in combinations(range(3),2):
            a,b=v[i]*w[j],v[j]*w[i]
            c.extend(((a+b)%P,(b-a)*ii%P))
        cols.append(c)
    return cols

@lru_cache(None)
def extra_column(k,point,atom):
    j,d,a,b=atom
    u=pow(U,k,P)
    ii,rt3,vv=mod_atoms(u,point)
    _,_,vb=mod_atoms(pow(u,-1,P),point)
    r,rb=vv[j],vb[j]
    axis=vv[1 if j==0 else 0]
    pv,pb=subcross(rb,axis),subcross(r,axis)
    qv,qb=subcross(rb,pb),subcross(r,pv)
    coeff=1 if j<3 else (rt3 if point=="F3" else 3)
    v=[(d*coeff*x+(a+b*ii)*y)%P for x,y in zip(pv,qv)]
    w=[(d*coeff*x+(a-b*ii)*y)%P for x,y in zip(pb,qb)]
    col=[2*x*y%P for x,y in zip(v,w)]
    for i,l in combinations(range(3),2):
        x,y=v[i]*w[l],v[l]*w[i]
        col.extend(((x+y)%P,(y-x)*ii%P))
    return col


def span_mod(columns,b):
    basis={}
    for j,original in enumerate([*columns,b]):
        row=list(original)
        for i in range(len(row)):
            val=row[i]
            if not val:continue
            if i in basis:
                pivot=basis[i]
                for k in range(i,len(row)):
                    row[k]=(row[k]-val*pivot[k])%P
            elif j<len(columns):
                inv=pow(val,-1,P)
                basis[i]=[x*inv%P for x in row]
                break
            else:
                return False
    return True

@lru_cache(None)
def exact_span(ids,point,rhs):
    if len(ids)>=9:raise ValueError("expected sparse support")
    bound=sum(abs(x) for x in rhs)
    for atom in ids:
        if isinstance(atom,int):
            bound*=10000
        else:
            _,d,a,b=atom
            # |p_l|<=2, |q_l|<=8, ||r||<=3; store twice the projector coordinates.
            maximum=6*abs(d)+8*(abs(a)+abs(b))
            bound*=6*maximum**2
    if bound>=P:raise ValueError("minor bound reaches the prime")
    for k in range(1,60):
        if gcd(k,60)==1:
            cols=modular_columns(k,point)
            if not span_mod([cols[i] if isinstance(i,int) else extra_column(k,point,i) for i in ids],rhs):
                return False
    return True
