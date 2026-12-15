"""Arb all-degree enclosure for the first invariant angular levels."""
import sys
from math import factorial
from contextlib import redirect_stdout
import io
from flint import arb, arb_poly as P, arb_series as series, ctx
import check_form as form
import audit_existence as eq
import audit_bound

if not __debug__:
    raise RuntimeError('Keep assertions on')

ORDER=22
CUT=28
SPIN=form.S
X=P([0,1])
d=P([1,0,-1])


def size(p):
    return sum((abs(t) for t in p),arb(0))


class Tube(eq.Tube):
    """Polynomial plus a pointwise error on [-1,1]."""
    def __init__(self,p,err=0):
        if not isinstance(p,P):
            p=P([p])
        q=P(p.coeffs()[:ORDER+1])
        # Only the tail is discarded, including all interval radii there.
        super().__init__(q,err+sum((abs(p[k]) for k in range(ORDER+1,p.length())),arb(0)))
    def lift(self,a):
        return a if isinstance(a,Tube) else Tube(a)
    def __add__(self,a):
        a=self.lift(a)
        return Tube(self.p+a.p,self.err+a.err)
    __radd__=__add__
    def __neg__(self):
        return Tube(-self.p,self.err)
    def __mul__(self,a):
        a=self.lift(a)
        return Tube(self.p*a.p,self.err*size(a.p)+a.err*size(self.p)+self.err*a.err)
    __rmul__=__mul__
    def low(self):
        return self.p[0]-size(self.p-self.p[0])-self.err
    def inv(self):
        q=P((1/series(self.p)).coeffs())
        assert self.low()>0
        return Tube(q,(size(1-self.p*q)+size(q)*self.err)/self.low())
    def __truediv__(self,a):
        return self*self.lift(a).inv()
    def __rtruediv__(self,a):
        return self.inv()*a
    def __pow__(self,n):
        assert n==2
        return self*self
    def sqrt(self):
        q=P(series(self.p).sqrt().coeffs())
        assert self.low()>0 and Tube(q).low()>0
        return Tube(q,(size(self.p-q*q)+self.err)/(self.low().sqrt()+Tube(q).low()))


def certified_profile(tau,quiet=False):
    """Apply the existing contraction to these particular numerical centers."""
    ctx.prec=224
    path=form.HERE.parent/('qnm_ingoing' if tau.startswith('-') else 'outward')/f'new_{tau}.json'
    data,k=audit_bound.polynomials(f'new_{tau}',path)
    orig=eq.profile
    hold=eq.enclose
    def profile(t):
        assert t.contains(arb(tau))
        return data,k
    def enclose(G,W,Q,s,r,radius,t):
        result=hold(G,W,Q,s,r,radius,t)
        # The same background proof with the tighter bound asserted explicitly.
        errs=[s*radius*factorial(k)/(1-1/r)**(k+1) for k in range(4)]
        g,g1,g2,g3=[eq.Tube(p,e) for p,e in zip(
           (G,G.derivative(),G.derivative().derivative(),G.derivative().derivative().derivative()),errs)]
        q=eq.Tube(Q,6*errs[0])
        q1=eq.Tube(Q.derivative(),6*errs[0])
        B=P([sum(-Q[k] for k in range(i+2,Q.length(),2)) for i in range(Q.length()-2)])
        b,b1=eq.Tube(B,3*errs[0]),eq.Tube(B.derivative(),3*errs[0])
        gs,g1s,g2s,bs,b1s,ps,p1s=[eq.Tube(P(z)) for z in data]
        U=q1*g1+q*g2+2*g*(1-g)-ps
        U1=(6*g-2)*g1+2*q1*g2+q*g3+2*g1*(1-2*g)-p1s
        R=g*U-q*g1*g1
        R1=g1*U+g*U1-q1*g1*g1-2*q*g1*g2
        ep=R.size()/g.lower()
        ep1=(R1.size()+ep*g1.size())/g.lower()
        errors=[(g-gs).size(),(g1-g1s).size(),(g2-g2s).size(),
                (b-bs).size(),(b1-b1s).size(),ep,ep1,abs(result[-1]-k)]
        assert all(e<arb('1e-13') for e in errors)
        return result
    try:
        eq.profile=profile
        eq.enclose=enclose
        with redirect_stdout(io.StringIO() if quiet else sys.stdout):
            endpoint=eq.certify(arb(tau))
            match(tau,endpoint)
    finally:
        eq.profile=orig
        eq.enclose=hold
    g,g1,g2,b,b1,p,p1=[Tube(P(z),arb('1e-13')) for z in data]
    return coefficients(g,p,b,g1,p1,b1,g2,Tube(k,arb('1e-13')))


def coefficients(*values):
    ctx.cap=ORDER+1
    return form.coefficients(Tube(X),*values,root=lambda u: Tube(u).sqrt() if isinstance(u,int) else u.sqrt())


def kerr():
    m=Tube(7)/26
    return coefficients(m,2*m*(1-m),1-3*m,*[Tube(0)]*4,8*m*m*m*(1-2*m)*(1-m)**2)


def bounds(profile):
    b,W,M,V=profile
    bk,Wk,Mk,Vk=kerr()
    def mag(u):
        return u.size().upper()
    def err(u):
        return arb(u.err).upper()
    def frob(W,M,V,fn):
        return (sum(fn(t)**2 for t in W.values()).sqrt(),
                (sum(fn(t)**2 for t in V)+2*sum(fn(t)**2 for t in M.values())).sqrt())
    def coeff(b,W,M,V,fn):
        return [fn(b),*frob(W,M,V,fn)]
    mixed=coeff(b-bk,{k:v-Wk[k] for k,v in W.items()},{k:v-Mk[k] for k,v in M.items()},
                [v-u for v,u in zip(V,Vk)],mag)
    errors=coeff(b,W,M,V,err)
    print('Kerr variation',*[float(t) for t in mixed])
    print('truncation',*[float(t) for t in errors])
    return mixed,errors



def integrate(p):
    return sum((2*p[i]/(i+1) for i in range(0,p.length(),2)),arb(0))


def modes(parity):
    """Return (degree, tensor channel, squared T norm, strip of normalized Legendre)."""
    P0,P1=P([1]),X
    out=[]
    for j in range(CUT+1):
        if j%2==parity:
            for i,s in enumerate(SPIN):
                if j<s:continue
                c=(arb((2*j+1)*factorial(j-s))/(2*factorial(j+s))).sqrt()
                p=P0*c
                for _ in range(s):p=p.derivative()
                out.append((j,i,(j-s)*(j+s+1),p))
        P0,P1=P1,((2*j+3)*X*P1-(j+1)*P0)*(arb(1)/(j+2))
    return out


def low(profile,parity):
    b,W,M,V=profile
    lab=modes(parity)
    H=[[arb(0) for _ in lab] for _ in lab]
    for row,(_,i,_,p) in enumerate(lab):
        s=SPIN[i]
        for col,(_,j,_,q) in enumerate(lab):
            if i==j and row>=col:
                v=integrate(d**s*(d*b.p*p.derivative()*q.derivative()+V[i].p*p*q))
            elif (i,j) in M:
                w=W[i,j].p*p.derivative() if (i,j) in W else P([])
                v=integrate(d**SPIN[j]*(M[i,j].p*p+w)*q)
            else:continue
            H[row][col]=H[col][row]=v
    return lab,H


def count(data,threshold,side):
    """Strict LDL inertia. side=1 gives a lower count, side=-1 an upper count."""
    lab,form=data
    h=[row.copy() for row in form]
    n=len(h)
    negative=0
    for j,(l,_,t,_) in enumerate(lab):
        e=arb('4e-9')+arb('5e-11')*t
        if l>=5 and side<0:
            e+=arb('.0001')*t
        h[j][j]+=side*e-threshold
    for k in range(n):
        pivot=h[k][k]
        assert pivot>0 or pivot<0, (k,pivot)
        if pivot<0:negative+=1
        for i in range(k+1,n):
            c=h[i][k]/pivot
            for j in range(k+1,i+1):
                h[i][j]-=c*h[j][k]
    return negative


def prove(profile):
    # Range, bandwidth and form estimates, with decimal slack.
    assert ORDER==22 and CUT==28
    b,W,M,V=profile
    assert b.lower()>arb('.192')
    mixed,errors=bounds(profile)
    assert all(v<arb(target) for v,target in zip(mixed,('.00017','.0055','.082')))
    assert all(v<arb(target) for v,target in zip(errors,('1e-11','2e-11','3e-9')))
    _,Wk,Mk,Vk=kerr()
    assert sum(t.size()**2 for t in Wk.values())<arb('1.59')**2
    assert all(t.lower()>arb('.76') for t in Vk)
    assert all(size(t.p)+t.err<arb('1e-30') for t in Mk.values())
    assert arb('.192')-2*arb('1.6')/29>arb('.08')
    # T^2 >= 24 on j>=5 and >=29^2 on j>=29.
    z=arb(24).sqrt()
    c=arb('.00017')+arb('.0055')*(1/z+arb(1)/29)+arb('.082')/(29*z)
    assert c*c<arb('.0001')*arb('.07')
    # Principal plus 0- and 1-order polynomial errors in the mixed block.
    eta=arb('1e-11')+arb('2e-11')*(1+arb(1)/29)+arb('3e-9')/29
    # Low j<=4 also couples to j>=29 through the remainder.
    assert eta<arb('2e-10')
    assert arb('1e-11')+arb('2e-11')+arb('1e-11')<arb('5e-11')
    assert arb('3e-9')+arb('2e-11')+arb('1e-11')<arb('4e-9')
    assert (arb('2e-10')*5)**2<arb('1e-11')*arb('.001')


def match(tau,endpoint):
    """Enclose the corresponding Kerr mass parameter and its j=4 level."""
    from matched import compare
    table={
       '0.1':('0.26924180807822','-0.00013859'),
       '-0.1':('0.26921946313521','0.00014198'),
       '0.25':('0.26925786802420','-0.00034018'),
    }
    center,lam=table[tau]
    compare(endpoint,center)
    m=arb(center)+arb(0,'1e-13')
    z=m/(1-3*m)
    assert arb('1.39')<z<arb('1.41')
    S=80
    D=S-8
    t=4+6*z
    def schur(value):
        mu=(4+12*z)*value
        Q=(S+16+24*z-mu)*(D-mu)-4*D*t
        assert Q>0 and D>mu
        return S+24+32*z-mu-12*S*t*(D-mu)/Q
    assert schur(arb(lam)-arb('1e-7'))>0>schur(arb(lam)+arb('1e-7'))
    print('matched Kerr j=4',lam,'+/-1e-7')


def verify(tau):
    print("tau",tau)
    profile=certified_profile(tau,False)
    prove(profile)
    # Fixed endpoints rounded out from a floating calculation. No trust in it.
    targets={'0.1':('-0.24278648','-0.17777541','0.00013707'),
             '-0.1':('-0.24303636','-0.17775566','-0.00014350'),
             '0.25':('-0.24259916','-0.17778947','0.00033063')}
    blocks=[low(profile,k) for k in (0,1)]
    for i,(center,parity,below) in enumerate(zip(targets[tau],(1,0,0),(0,0,1))):
        a,b=[arb(center)+sign*arb('1e-7') for sign in (-1,1)]
        c=count(blocks[parity],a,-1)
        e=count(blocks[parity],b,1)
        print(i+1,parity,center,'+/-1e-7',c,e)
        assert c==below and e==below+1
    for parity in range(2):
        assert count(blocks[parity],arb('.20'),-1)==(1 if parity else 2)


if __name__=='__main__':
    for tau in ('0.1','-0.1','0.25'):
        verify(tau)
