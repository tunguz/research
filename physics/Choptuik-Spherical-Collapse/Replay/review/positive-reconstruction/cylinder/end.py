"""Spacelike end operator norm and optional short-trace radiation price."""
from fractions import Fraction as F
from dyadic import point as p, check, root, exp


class Majorant:
    """(upper bound, Lipschitz constant) in the scaled sup metric."""
    def __init__(self,b,L=0):
        self.b,self.L=F(b),F(L)
        check(self.b>=0 and self.L>=0,'negative majorant')

    def __add__(self,x):
        if not isinstance(x,Majorant):
            x=Majorant(x)
        return Majorant(self.b+x.b,self.L+x.L)

    __radd__=__add__

    def __mul__(self,x):
        if not isinstance(x,Majorant):
            x=Majorant(x)
        return Majorant(self.b*x.b,self.L*x.b+x.L*self.b)

    __rmul__=__mul__

    def inverse(self,lower):
        check(0<lower<=self.b,'positive reciprocal margin')
        return Majorant(1/F(lower),self.L/lower**2)

    def string_pair(self):
        return [str(self.b),str(self.L)]


def prove():
    q=F(1,1024)
    check(exp(5)<1024,'end past tail')
    trace=1+2+8*q
    check(1-2*trace*q>F('.99'),'trace continuation')
    radius=F(1,4)
    Plow=1-radius
    P=Majorant(1+radius,1)
    R=P.inverse(Plow)
    f=Majorant(2+radius,1)
    m=Majorant(trace+radius,1)
    effect=2*q*m*R
    lower=1-effect.b
    d=1+effect
    check(lower>F('.99'),'trial d')
    check(4*Plow**2/d.b>2 and 4*P.b**2/lower<7,'metric')
    H=2*P*P*m*R*R*d.inverse(lower)
    J=F(1,2)*H*f*R
    theta=q*J+P*f*R
    cost=d*R*theta*theta
    rows=[q*t for t in (H,H,J,cost)]
    displacement=max(t.b for t in rows)
    contraction=max(t.L for t in rows)
    check(displacement<F('.027')<radius and contraction<F('.171')<1,'contraction')
    check(J.b<28 and trace+q*cost.b<F('3.03'),'ADM')
    flux=(p(F(1,4096))+p(J.b)/(root(3)*p(1024)*root(1024)))**2
    check(flux<p('5.28e-7'),'radiation')
    return dict(trace=str(trace),d_lower=str(lower),J=J.string_pair(),
                map_B_L=[r.string_pair() for r in rows],
                adm_upper=str(trace+q*cost.b),flux=flux.pair(),
                displacement=str(displacement),contraction=str(contraction))


if __name__=='__main__':
    print(prove())
