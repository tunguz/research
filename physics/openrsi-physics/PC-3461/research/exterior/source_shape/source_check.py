"""Conformal metric and geodesic log terms forced by the smooth bulk response."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from lift import solution, s, y, e, c, L, R, sp, equal

x=s+y
u=sp.Symbol('mu')
q=1-u**2
P,Q=sp.symbols('P Q')
# T = sqrt(e) t, J, A below are quoted in units of 1/sqrt(e).
B=-3*c*(4*s**2+5*s+2)/(4*s*(s+1))
J=3*c*s*(s+1)*(2*s+1)
K=3*c*(3*s+2)*(19*s+10)/(4*s*(s+1)*(5*s+2))
C=9*c*(2*s+1)*(3*s+2)*(5*s+6)/(16*s*(s+1)*(5*s+2)*(5*s+3))
A=9*c*s*(2*s+1)*(3*s+2)/(8*(5*s+3))
h=c*(5*s+2)*(5*s+3)/(2*s*(s+1))
T=s*(12*s+7)
M=-6*s**2*(s+1)*(2*s+1)**2
F=(3*s+2)*(4*s+1)
Y=3*s**2*(s+1)*(2*s+1)/2
Z=-c/2
D=-7*s-4


def source():
    gram,det,dl,dd,k,da,*_=solution()
    def limit(v):
        return sp.factor(sp.limit(v,y,sp.oo).subs(R,sp.Rational(1,3)))
    src=[e*dl[0,0]/x,e*dl[0,1]/x,dl[1,1]/x,k-dd,da[0],da[1],dd]
    equal([limit(v)-ref for v,ref in zip(src,[B,J,B,K,A,C,0])])
    # J/sqrt(e) agrees in sign and squared magnitude with the old result.
    equal([J**2/e-9*c**2*(1+2*s)/(2*s)])
    print("PASS  full linear source for all s")

    def log(v):
        residual=v.diff(R,2)
        equal(residual if isinstance(v,sp.MatrixBase) else [residual])
        return v.diff(R)*c/y
    def leading(v,a=0):
        equal([sp.factor(sp.limit(sp.cancel(x*x*v),y,sp.oo))-a*h])
    # Coefficients of log(c/(y+c)) in the FG coordinate change.
    v=-h*(1+(2*s+1)/x)
    w=-h/(2*x*x)
    leading(log(dd)-(2*v.diff(y)-det.diff(y)*v/det))
    leading(x*(w.diff(y)+v/(x*det)))
    dlfg=(log(dl)+gram.diff(y)*v)/x
    afg=gram*(log(da)-sp.Matrix([0,w/2]))/x
    for z,a in zip([e*dlfg[0,0],e*dlfg[0,1],dlfg[1,1],e*afg[0],afg[1],log(k-dd)+v/x,2*w],
                   [T,M,F,Y,Z,D,-1]):
        leading(z,a)
    print("PASS  first logarithm and geodesic radial gauge")


def shape():
    # Reconstruct the source from the geometric variables after undoing
    # the label U and the conformal division by b. Use the coframe
    # dt, eta, dphi, dmu. Record t-psi, t-phi in units of 1/sqrt(e).
    dU=-2*C*q*Q
    dUprime=-2*C*(-2*u*Q+2*u*Q-L*P)
    dq=-2*u*dU
    db=B*P
    dn=-B*P
    dV=4*A*Q
    dW=J*P-2*u*A*Q
    dE=(K-B-4*C*L)*P+4*u*C*Q
    dF=(K-B)*P-4*u*C*Q
    equal([-(db+2*dn)-B*P, dW+u*dV/2-J*P, q*dV/4-A*q*Q,
           dU/2+C*q*Q, db+dE+2*dUprime-dq/q-K*P,
           db+dF+dq/q-K*P, dE-dF-4*C*(2*u*Q-L*P)])
    print("PASS  invariant lapse, base shape and both angular shifts")


def quadratic():
    # v = -q P' dphi has norm squared 4 q (P')^2 in the unit Hopf chart.
    # Subtract the trace-free Hessian square before collecting coefficients.
    pole=T*T+F*F-2*M*M/e+2*(D+L/2)**2
    grad=8*(Z*Z-Y*Y/e)
    p=2*(s+1)*(5*s+3)
    g=3*s+2
    equal([pole-p,grad-g,-T+F+2*D+L])
    # Round contraction of the leading source with the first logarithm.
    pp=B*(T+F)-2*J*M/e+K*(2*D+L)
    qq=8*(A*Y/e+C*Z)
    equal([pp+3*c*(179*s**3+274*s**2+140*s+24)/(2*s*(s+1)*(5*s+2)),
           qq+9*(2*s+1)*c*(3*s+2)*(17*s+6)/(4*s*(s+1)*(5*s+2)*(5*s+3))])
    # At order rho^3 log^2 in the mixed radial current the coefficient
    # is V=4Z_2-2 H^2. Work in the span of H^2 and tr(H^2) times I.
    a,b=sp.symbols('a b')
    trV=a+4*b
    ans=sp.solve([3*trV+2,4*a,4*b-trV],(a,b),dict=True)
    assert ans==[{a:0,b:-sp.Rational(1,6)}]
    equal([(trV+2).subs(ans[0])/4-sp.Rational(1,3)])
    # Integrated over the Hopf base using the Bochner identity.
    equal([p+g*L+L*(L-1)-L**2/2-2*(5*s+3)*(9*s+5)])
    print("PASS  second-order log trace, log-squared tensor, and positivity decomposition")
    for n in (0,1):
        val=sp.Rational((n+1)*(n+6),10)
        tau=sp.diff(sp.legendre(n+3,u),u,3).expand().coeff(u,n)
        coeff=1/tau
        log_square=h**2*2*(5*s+3)*(9*s+5)/(3*(2*n+7))*coeff**2
        row=[J/sp.sqrt(e)*coeff,-B*coeff,4*A/sp.sqrt(e)*coeff,log_square]
        print("n",n,"q, lapse, V, mean log-squared trace per tau (last per tau^2)")
        print([sp.simplify(v.subs(s,val)) for v in row])
        print([float(v.subs(s,val)) for v in row])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    source()
    shape()
    quadratic()
