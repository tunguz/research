"""High precision local Taylor transfer. Truncation errors are NOT enclosed."""
from functools import lru_cache
from flint import ctx, arb, arb_series, arb_mat
from sympy.printing.pycode import PythonCodePrinter
import sympy as sy
from endpoints import equations, transformed, chart, IN, OUT, infinity


class RealPrinter(PythonCodePrinter):
    def _print_Rational(self, expr):
        return f"(real({expr.p})/{expr.q})"


def compile_matrix(args,M):
    return sy.lambdify(args,M.tolist(),modules=[{"real":arb},"math"],
                       cse=True,printer=RealPrinter())


@lru_cache(None)
def raw():
    return equations()


@lru_cache(None)
def build(is_inner):
    args,R=raw()
    H,G,F=transformed(*chart(IN if is_inner else OUT),R)
    C=-H[:,:5].inv()*H[:,5:]
    E=C.col_join(sy.eye(10))
    X=-G[:5,:].inv()*F[:5,:]*E
    M=F[10:,:]*E+G[10:,:]*X
    if is_inner:
        A,_=chart(OUT)
        _,B=chart(IN)
        J=A*B
        K=J*G
        T=J[10:,5:]*E-K[10:,:]*K[:5,:].inv()*J[:5,5:]*E
        return compile_matrix(args,M),compile_matrix(args,T)
    return compile_matrix(args,M),compile_matrix([sy.Symbol("w")],infinity(args,R)[:,5:])


def data(y,sigma):
    s=arb(7)/5
    x=y+s
    c=s*s*(1+2*s)
    a=x+1+2*s
    H=x*x+c
    N=(x/a).sqrt()/2
    z=sigma*(H/a).sqrt()/y
    l=2/x.sqrt()
    p=2*(H/x).sqrt()/x
    r=y/(2*x)
    d=x*y/H-r
    A=1+y/(2*a)-x*y/H
    b=4*N*(2*s*(1+s)**2*c).sqrt()/H
    return p,l,z,N,-A/N,d/N,r/N,b/(2*N),A,d,b,r


def normalize(B):
    Q=[]
    for j in range(5):
        v=arb_mat([[B[i,j]] for i in range(10)])
        for q in Q:
            v-=q*(q.transpose()*v)[0,0]
        Q.append(v/(v.transpose()*v)[0,0].sqrt())
    return arb_mat(10,5,[q[i,0] for i in range(10) for q in Q]).mid()


def flow(B,u,v,h,inner,sigma):
    op=build(inner)[0]
    n=int(abs(float(v-u))/h)+1
    du=(v-u)/n
    t=arb_series([0,du]).exp()
    for i in range(n):
        y=t*(u+i*du).exp()
        entries=[du*x for row in op(*data(y,sigma)) for x in row]
        jets=[a.coeffs() if isinstance(a,arb_series) else [a] for a in entries]
        M=[arb_mat(10,10,[q[j] if j<len(q) else 0 for q in jets]) for j in range(ctx.cap)]
        V=[B]
        S=B
        for j in range(1,ctx.cap+1):
            C=M[0]*V[-1]
            for k in range(1,j):
                C+=M[k]*V[-1-k]
            V.append(C/j)
            S+=V[-1]
        B=normalize(S)
    return B


def determinant(sigma,w=40,U=25,h=.4,transition='-6.7',match='-2'):
    sigma=arb(sigma)
    s=arb(7)/5
    start=(sigma*(s**3*2*(1+s)).sqrt()/(2*(1+3*s)*w)).log()
    v=arb(transition)
    m=arb(match)
    z=data(start.exp(),sigma)[2]
    L=arb_mat(10,5,[int(i%5==j)*(1 if i<5 else z/2) for i in range(10) for j in range(5)])
    L=flow(L,start,v,h,True,sigma)
    L=normalize(arb_mat(build(True)[1](*data(v.exp(),sigma)))*L)
    L=flow(L,v,m,h,False,sigma)
    R=normalize(arb_mat(build(False)[1](sigma)))
    R=flow(R,arb(U),m,h,False,sigma)
    return arb_mat([x+y for x,y in zip(L.tolist(),R.tolist())]).det()


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--order',type=int,default=36)
    parser.add_argument('--step',type=float,default=.4)
    parser.add_argument('--bits',type=int,default=180)
    parser.add_argument('--w',type=int,default=40)
    parser.add_argument('--U',type=int,default=25)
    parser.add_argument('--iterations',type=int,default=4)
    parser.add_argument('--transition',default='-6.7')
    parser.add_argument('--match',default='-2')
    parser.add_argument('--initial',default='.00282020163615365')
    a=parser.parse_args()
    ctx.prec=a.bits
    ctx.cap=a.order
    sigma=arb(a.initial)
    slope=arb('-.2057')
    for i in range(a.iterations):
        D=determinant(sigma,a.w,a.U,a.step,a.transition,a.match).mid()
        if i:
            slope=(D-D0)/(sigma-s0)
        print(i,sigma,D,flush=True)
        s0,D0=sigma,D
        sigma=(sigma-D/slope).mid()
