"""Check every coefficient of the radial quadratic form by exact symbolic algebra."""
import sympy as sy
import check_form as form

if not __debug__:
    raise RuntimeError('Keep assertions on')


def verify():
    a,c,e,h,j=sy.symbols('a c e h j')
    y=sy.Matrix([a,c,e,h,j])
    dn=sy.symbols('ad cd ed hd jd')
    A,C,E,H,J=a/sy.sqrt(6),c/sy.sqrt(2),e/sy.sqrt(2),h/sy.sqrt(2),j/sy.sqrt(2)
    Y=sy.Matrix([[-A+H,C,J],[C,2*A,E],[J,E,-A-H]])
    g,p,b,gp,pp,bp,gpp,k=sy.symbols('G P B g1 p1 b1 g2 K',positive=True)
    x,r=sy.symbols('x r',real=True)
    d=1-x*x
    v=sy.sqrt(b/g)
    F=sy.sqrt(k)/(2*g*p)
    def diff(f):
        return (f.diff(x)+gp*f.diff(g)+bp*f.diff(b)+pp*f.diff(p)+gpp*f.diff(gp))
    w=-v*gp/g
    l=v*pp/(2*p)
    m=diff(v)-l
    xi=x/r
    R0=d*w*w/2-v*(d*diff(w)-x*w)-1
    R1=p/(2*g*g)-d*l*w-1
    R2=-(d*m-x*v)*w-1
    R12=-F*r*w
    Ric=sy.Matrix([[R0,0,0],[0,R1,R12],[0,R12,R2]])
    drift=sy.Matrix([r*w*g,-sy.sqrt(p),0])
    D=[sy.Matrix([[0,0,0],[0,0,-F],[0,F,0]]),
       sy.Matrix([[0,-r*l,-F],[r*l,0,0],[F,0,0]]),
       sy.Matrix([[0,-F,-r*m+xi*v],[F,0,0],[r*m-xi*v,0,0]])]
    Q=6*g*(Y*Ric*Y).trace()+(6-4*p/g+2*g+g*Ric.trace())*(Y*Y).trace()
    for i,omega in enumerate(D):
        T=omega*Y-Y*omega
        if i==0:
            T+=v*Y.subs(dict(zip(y,dn)))+r*w*Y
        Q+=g*(T*T).trace()+2*((Y*drift).dot(T[:,i])-Y[:,i].dot(T*drift))
    # dn_i stands for r*y_i'. Work backward through the integrations by parts.
    B,W,M,V=form.coefficients(x,g,p,b,gp,pp,bp,gpp,k,sy.sqrt)
    L=g*v*w
    H=0
    for i,s in enumerate(form.S):
        H+=B*(dn[i]**2+s*s*xi**2*y[i]**2)+2*r*L*dn[i]*y[i]
        H+=(V[i]+diff(d*L)-s*diff(x*B))*y[i]**2
    for (i,j),val in W.items():
        H+=val*(dn[i]*y[j]-dn[j]*y[i])
        H+=(2*r*M[i,j]-r*diff(val)+(2*form.S[i]+1)*xi*val)*y[i]*y[j]
    H+=2*d*M[0,3]*y[0]*y[3]
    test=sy.Poly(sy.expand(r*r*(Q-H)),*y,*dn)
    for part in test.coeffs():
        assert sy.cancel(part.subs(r**2,d))==0
    print('PASS exact weak-form identity, five tensor components, including mixed derivatives')


if __name__=='__main__':
    verify()
