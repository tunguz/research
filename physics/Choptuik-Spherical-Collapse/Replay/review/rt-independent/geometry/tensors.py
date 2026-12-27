"""Exact first-jet elimination and coordinate Ricci checks for the RT system."""
from itertools import product
import sympy as sy

x,nu=sy.symbols('x nu')
P,N=1,-1
SIG=(N,P)
VAL=sy.symbols('a bm bp cm cp fm fp')
JET={s:sy.symbols(f'd{s+1}_0:7') for s in SIG}
MIX=sy.symbols('j0:7')


def residuals(s,v,dv):
    # Complete equations, in the order (1, 2, 2-sharp, 3, 4).
    a=v[0]
    i=1 if s==N else 2
    j=3-i
    b,B=v[i],v[j]
    c,f=v[i+2],v[i+4]
    H=(a-b-B)**2/4
    rates=[H-b*(a+B)+c*(a+b-B)-f**2,H-2*b*B,
           b*(2*c-b)-f**2,b*B-H-f*v[j+4],-f*B-v[j+4]*b]
    linear=[2*a,a+b+B,2*(b-c),-a,f+v[j+4]]
    return [x*(dv[k]+s*nu*v[k]+u)+nu*l for k,u,l in
            zip([0,j,i,j+2,j+4],rates,linear,strict=True)]


class Proof:
    def __init__(self):
        self.checked=[]

    def zero(self,name,v):
        if name in self.checked:
            raise RuntimeError(name)
        expr=sy.cancel(v)
        if expr!=0:
            raise ArithmeticError(name,expr)
        self.checked.append(name)


def along(v,jets):
    return sum((sy.diff(v,k)*w for k,w in jets.items()),sy.S.Zero)


def null(s,v,mixed=1):
    directions={x:nu*(1+s*x),**dict(zip(VAL,JET[s],strict=True))}
    for i,a in enumerate(JET[-s]):
        directions[a]=MIX[i]+(mixed*nu*(JET[N][i]+JET[P][i]) if s==N else 0)
    if any(v.has(q) for q in JET[s]):
        raise ValueError('second derivative requires same-direction jet')
    return along(v,directions)


def projected(check):
    r,q=(residuals(s,VAL,JET[s]) for s in SIG)
    perm=[0,2,1,4,3,6,5]
    reflect={x:-x}
    for i,j in enumerate(perm):
        reflect[VAL[i]]=-VAL[j]
        for sign in SIG:
            reflect[JET[sign][i]]=JET[-sign][j]
    for i,u in enumerate(r):
        check('parity_'+str(i),q[i].xreplace(reflect)+u)
    a,b,c,d,e,f,g=sy.symbols('a b c d e f g')
    sub=dict(zip(VAL,[a,b+c,c-b,d+e,e-d,f+g,g-f],strict=True))
    polynomial=[(b-d)*a-2*b*e+2*f*g,a*a/4-a*c+2*b*b-c*c,
                f*f-g*g-b*b-a*a/4+a*c,2*(b*f-c*g)]
    selected=[(q[0]-r[0])/2,q[1],q[3],q[4]]
    m=JET[P]
    leading=[(m[0]-JET[N][0])/2,m[1],m[3],m[5]]
    for i,(y,z,t,u,L) in enumerate(zip(selected,polynomial,leading,[a,b+c,d+e,f+g],
                                         [0,a+2*c,-a,2*g],strict=True)):
        check('primary_'+str(i),y.xreplace(sub)-x*(z+t+nu*u)-nu*L)
    for s,rows in zip(SIG,[r,q],strict=True):
        A=nu+x*(VAL[0]-VAL[1]-VAL[2])/2
        i=1 if s==N else 2
        check('frame_'+str(i),rows[0]-rows[1]-rows[2]-2*(null(s,A)-A*(VAL[i]-VAL[i+2])))
    for i,j in [(3,3),(5,4)]:
        check('closure_'+str(j),r[j]-q[j]-x*(JET[N][i+1]-JET[P][i]-nu*(VAL[i]+VAL[i+1])))


def compatibility(check,mixed=1):
    r,q=(residuals(s,VAL,JET[s]) for s in SIG)
    top=(x*(null(P,r[0])+nu*r[0]-null(N,q[0],mixed)+nu*q[0])/2,
         x*(null(P,r[2])+nu*r[2]-null(N,q[1],mixed)+nu*q[1]))
    # Reduce modulo the ten residuals and verify the elimination has zero remainder.
    a,b,c,d,e,f,g=sy.symbols('a b c d e f g')
    z,h,k=sy.symbols('z h_even h_odd')
    values=dict(zip(VAL,[a,b+c,c-b,d+e,e-d,f+g,g-f],strict=True))
    rhs=[x*((b-d)*z-(a/2+e)*h+(b+d)*k),
         nu*z+x*((a/2-c)*z+(2*b-c-a/2)*(h+k))]
    for j,v in enumerate(top):
        combination=0
        reduced=0
        for s,rows in zip(SIG,(r,q),strict=True):
            for i,t in enumerate(rows):
                lead=[q for q in JET[s] if t.has(q)]
                if len(lead)!=1 or sy.diff(t,lead[0])!=x:
                    raise ArithmeticError('principal jet')
                multiplier=sy.cancel(-sy.diff(v,lead[0])/x)
                combination+=multiplier*t
                reduced+=multiplier*([z,0,k-s*h,0,0][i])
        check('jet_syzygy_'+str(j),v+combination)
        check('sharp_'+str(j),reduced.xreplace(values)-rhs[j])


class Metric:
    """General 4D calculation in spherical symmetry, evaluated at the equator."""
    def __init__(self,names):
        self.z=sy.Symbol('z')
        self.dep=[{},{}]
        self.f={}
        for name in names:
            val,u,v,uu,uv,vv=sy.symbols(f'{name} {name}0 {name}1 {name}00 {name}01 {name}11')
            self.f[name]=[val,u,v]
            self.dep[0].update({val:u,u:uu,v:uv})
            self.dep[1].update({val:v,u:uv,v:vv})
        self.dep[1][x]=1
        self.dep.extend(({self.z:1},{}))

    def D(self,i,expr):
        return along(expr,self.dep[i])

    def calculate(self,check,tag,base,area2,scalar):
        z=self.z
        I=range(4)
        g=sy.diag(base,area2/(1-z*z),area2*(1-z*z))
        inv=sy.simplify(g.inv())
        if sy.simplify(g*inv)!=sy.eye(4):
            raise ArithmeticError('metric inverse')
        dg={(i,j,k):self.D(k,g[i,j]) for i,j,k in product(I,repeat=3)}
        gamma={}
        for a,i,j in product(I,repeat=3):
            gamma[a,i,j]=sy.cancel(sum(inv[a,b]*(dg[b,i,j]+dg[b,j,i]-dg[i,j,b])/2 for b in I))
        # Differentiate before restriction at z=0.
        div={(i,j):sum(self.D(a,gamma[a,i,j])-self.D(j,gamma[a,i,a]) for a in I)
             for i,j in product(I,repeat=2)}
        gamma={k:v.subs(z,0) for k,v in gamma.items()}
        ric=sy.zeros(4)
        for i,j in product(I,repeat=2):
            ric[i,j]=sy.cancel(div[i,j].subs(z,0)+sum(
                gamma[a,b,a]*gamma[b,i,j]-gamma[a,b,j]*gamma[b,i,a] for a,b in product(I,repeat=2)))
            if (i>=2 or j>=2) and i!=j:
                check(tag+'_mixed_'+str(i)+str(j),ric[i,j])
        check(tag+'_round',ric[2,2]-ric[3,3])
        check(tag+'_symmetric',ric[0,1]-ric[1,0])
        df=sy.Matrix([self.D(i,scalar) for i in I])
        wave=sum(inv[i,j].subs(z,0)*(self.D(i,df[j])-sum(gamma[a,i,j]*df[a] for a in I))
                 for i,j in product(I,repeat=2))
        return ric,df,sy.cancel(wave)


def rt(check):
    # A is the angular frame coefficient, E=exp(zeta). Use derivatives
    # of the raw fields A,E rather than log jets with extra constraints.
    space=Metric(['A','E','p'])
    A,E,p=(space.f[k][0] for k in ['A','E','p'])
    base=sy.Matrix([[x*x-1,-x/nu],[-x/nu,1/nu**2]])/E**2
    ric,df,wave=space.calculate(check,'rt',base,(x/(E*A))**2,p)
    def D(s,f):
        return s*space.D(0,f)+nu*(1+s*x)*space.D(1,f)
    values=[2*(A-nu)/x+2*nu*(space.D(1,A)/A+space.D(1,E)/E)]
    values.extend(D(s,A)/A+D(s,E)/E-s*nu for s in SIG)
    values.extend(D(s,E)/E-s*nu for s in SIG)
    values.extend(D(s,p) for s in SIG)
    r,q=(residuals(s,values,[D(s,f) for f in values]) for s in SIG)
    t=[a+b for a,b in zip(r,q,strict=True)]
    frame=sy.Matrix([[1,0,0,0],[nu*x,nu,0,0],[0,0,A/x,0],[0,0,0,A/x]])
    check('rt_frame_metric',sum(v*v for v in frame.T[:2,:2]*base*frame[:2,:2]-sy.diag(-1,1)/E**2))
    R=frame.T*(ric-2*df*df.T)*frame
    check('ric_00',2*x*R[0,0]+t[1]-t[2]+t[3])
    check('ric_11',2*x*R[1,1]-t[0]-t[3])
    check('ric_01',2*x*R[0,1]+r[0]-q[0]+r[3]-q[3])
    check('ric_22',4*x*R[2,2]-t[0]-t[1]+t[2])
    check('ric_33',R[2,2]-R[3,3])
    check('rt_scalar',2*x*wave/E**2-t[4])


def double_null(check):
    space=Metric(['R','L','p'])
    (r,u,v),(l,*_),p=(space.f[k] for k in ['R','L','p'])
    base=sy.Matrix([[0,-l*l/2],[-l*l/2,0]])
    ric,df,wave=space.calculate(check,'null',base,r*r,p[0])
    check('radial_sign',l*l*ric[2,2]-l*l-4*(u*v+r*space.D(0,v)))
    check('null_wave',-r*l*l*wave/4-r*space.D(0,p[2])-u*p[2]-v*p[1])
    check('scalar_curvature',2*(df[:2,:].T*base.inv()*df[:2,:])[0]+8*p[1]*p[2]/l**2)
    W=sy.Symbol('W')
    pull=sy.Matrix([[1/W,0],[-u/(v*W),1/v]])
    g=l*l/(2*W*v)
    b=-2*u/W
    bondi=pull.T*base*pull
    check('bondi_UU',bondi[0,0]+g*b)
    check('bondi_Ur',bondi[0,1]+g)
    check('bondi_rr',bondi[1,1])


def bondi(check,factor=4):
    space=Metric(['g','b','psi'])
    g,b,p=(space.f[k][0] for k in ['g','b','psi'])
    base=sy.Matrix([[-g*b,-g],[-g,0]])
    ric,df,wave=space.calculate(check,'bondi',base,x*x,p)
    check('bondi_constraint',x*(ric[1,1]-factor*df[1]**2)/2-space.D(1,g)/g+2*x*df[1]**2)
    check('bondi_angular',g*ric[2,2]-g+b+x*space.D(1,b))
    H=space.D(1,x*p)
    check('bondi_transport',x*g*wave+2*space.D(0,H)-b*space.D(1,H)-x*space.D(1,b)*df[1])


def coordinates(check):
    # u=-(1+x)exp(-nu*t), v=-(1-x)exp(-nu*t).
    t,E,A=sy.symbols('t E A')
    r=x/(E*A)
    b=sy.exp(-nu*t)
    u,v=-(1+x)*b,-(1-x)*b
    transform=sy.Matrix([u,v]).jacobian([t,x])
    check('det_chart',transform.det()-2*nu*b*b)
    check('reflection',(u-v)/(u+v)-x)
    metric=sy.Matrix([[0,-1],[-1,0]])/(2*(nu*b*E)**2)
    base=transform.T*metric*transform
    for i,j in [(0,0),(0,1),(1,1)]:
        check('chart_'+str(i)+str(j),base[i,j]-[[x*x-1,-x/nu],[-x/nu,1/nu**2]][i][j]/E**2)
    check('axis_rv',sy.diff(r,x).subs(A,nu)*transform.inv()[1,1].subs(x,0)-1/(2*nu*b*E))
    check('axis_ru',sy.diff(r,x).subs(A,nu)*transform.inv()[1,0].subs(x,0)+1/(2*nu*b*E))
    y,w=sy.symbols('y w')
    angle=(1-y)/(1+y)
    tau=t-sy.log(1+y)/nu
    check('cone_tau',sy.diff(tau,y)+1/(nu*(1+y)))
    check('cone_xi',sy.diff(angle,y)+(1+angle)/(1+y))
    check('cone_log_r',-(nu/angle+w)/(nu*(1+y))+1/(1-y)+w/(nu*(1+y)))
    check('clock',(nu*(1-x)/x-(w-nu)).subs(x,1)-nu+w)
    minus,plus=[sy.Matrix([s,nu*(1+s*x)]) for s in SIG]
    bracket=plus.jacobian([t,x])*minus-minus.jacobian([t,x])*plus-nu*(plus+minus)
    check('null_bracket',bracket.dot(bracket))


def identities():
    result=Proof()
    for test in (projected,compatibility,rt,double_null,bondi,coordinates):
        test(result.zero)
    return result.checked
