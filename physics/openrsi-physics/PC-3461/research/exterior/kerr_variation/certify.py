"""Certify negativity using Arb on 26+100 rational panels."""
from pathlib import Path
from flint import acb, arb, ctx, fmpq, fmpq_poly
from fractions import Fraction
from energy import energy

def basis(i):
    f = fmpq_poly([1])
    for j in range(5):
        if i!=j:
            f=f*fmpq_poly([-j,4])/(i-j)
    return f

def interior(table, n, dual_bound=False):
    h=fmpq(2)**(n-14)
    polys = [sum((r*basis(i) for i,r in enumerate(column)),fmpq_poly([0]))
             for column in zip(*table[4*n:4*n+5])]
    def jet(p):
        return (tuple(map(arb,p.coeffs())),tuple(map(arb,(p.derivative()/h).coeffs())))
    jets=[jet(p) for p in polys]
    def quad(t, _analytic):
        x=fmpq(7,5)+h*(1+t)
        def evaluate(coeffs):
            y=0
            for c in reversed(coeffs): y=y*t+c
            return y
        data=[]
        for i,(p,q) in enumerate(jets):
            v,w=evaluate(p),evaluate(q)
            if i<3:
                v,w=v/x**2,(w-2*v/x)/x**2
            data.append((v,w))
        return h*energy(x,data,dual_bound)
    return quad

def exterior(n, dual_bound=False):
    h=(fmpq(7,5)+4096)*2**n
    def quad(t, _analytic):
        x=h*(1+t)
        v=(100-n-t)/100/x**2
        w=-1/(100*x**2*h)-2*v/x
        return h*energy(x,[(v,w)]+[(0,0)]*4,dual_bound)
    return quad

def integrate(f):
    result=acb.integral(f,0,1,abs_tol=1e-13,rel_tol=1e-13)
    assert result.is_finite() and result.imag.contains(0)
    return result.real

def rational(a):
    r=Fraction(a)
    return fmpq(r.numerator,r.denominator)

def check(filename, threshold, floor):
    print(filename)
    ctx.prec=180
    table=[[rational(r) for r in l.split()] for l in Path(__file__).with_name(filename).read_text().splitlines()]
    assert len(table)==105 and all(len(r)==5 for r in table)
    assert table[0]==[0]*5 and table[-1]==[1,0,0,0,0]
    a=sum(integrate(interior(table,n)) for n in range(26))
    print("interior",a,flush=True)
    b=sum(integrate(exterior(n)) for n in range(100))
    print("exterior",b)
    print("total",a+b)
    assert a+b < arb(threshold)
    J=sum(integrate(interior(table,n,True)) for n in range(26))
    J+=sum(integrate(exterior(n,True)) for n in range(100))
    rate=(-(a+b)/(4*J)).sqrt()
    print("dual integral",J)
    print("conditional growth rate bound",rate)
    assert rate > arb(floor)

if __name__=="__main__":
    check("trial.txt", "-0.014", "0.00000236")
    check("rate.txt", "-0.0095", "0.0006907")
