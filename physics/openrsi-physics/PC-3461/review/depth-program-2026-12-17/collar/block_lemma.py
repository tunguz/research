"""Certified constants for the passage block near the saddle-focus E+ (piece 1 of the depth program).

Everything is enclosed with python-flint arb balls (outward rounding). The structural identities
(exact eigenbasis, M P = P D, S^{-1} N0 S = -gamma/2 + omega J) are checked symbolically in symcheck.py.

Coordinates. X = (r, G, A, u, v) of UNIFORM_SHOT.md (6); E+ = (2 gamma, m, 0, 0, 0);
X = E+ + P c, c = (l, x, xi1, xi2, w): l unstable (rate gamma), x strong stable (-2 gamma),
xi = S^{-1}(u, v) focus (rotation at omega, decay gamma/2), w neutral (slaved by the conserved K).
Mode angle phi = arg S^{-1}Gamma for the divided mode Gamma, phi' = omega + e(phi, rho, g).

The lemma (README section 3) needs, for a box B = {|l|<=L, |x|<=Xb, |xi|<=Xi} on the level set K = K0
and a cone {|dx| <= ax |dl|, |dxi| <= axi |dl|}, the inequalities (B1)-(B3), (C1)-(C2) and Q > 0.
Usage: python block_lemma.py K_lo K_hi [L Xb Xi ax axi Lx Lxi]
"""
import sys, json
import sympy as sp
from flint import arb, arb_mat, ctx
from arbpoly import *
ctx.prec=160

def Kfun(m): return 8*m**3*(1-m)**2*(1-2*m)

def enclose_m(Klo,Khi):
    """ball containing the upper root m(K) for every K in [Klo,Khi] (K decreasing in m on (1/3,1/2))."""
    def root(Kv,side):
        lo,hi=1/3,0.5
        for _ in range(200):
            mm=(lo+hi)/2
            if float(Kfun(arb(mm)))>float(Kv): lo=mm
            else: hi=mm
        a,b=arb(lo)-arb('1e-13'),arb(hi)+arb('1e-13')
        assert Kfun(a)>Kv and Kfun(b)<Kv and a>arb(1)/3 and b<arb('0.5')
        return a if side=='lo' else b
    mlo=root(arb(str(Khi)),'lo'); mhi=root(arb(str(Klo)),'hi')
    return arb((mlo+mhi)/2, (mhi-mlo)/2+arb('1e-40'))

def basis(m):
    g=(3*m-1).sqrt(); w=(25-35*m).sqrt()/2
    Dl=9*g**4+40*g**2*w**2+16*w**4; D2=9*g**2+4*w**2
    cols=[[2/g**2,1/g,arb(1),arb(0),arb(0)],
          [arb(1),arb(0),arb(0),arb(0),arb(0)],
          [48*g/Dl,4*(3*g**2-4*w**2)/Dl,-6*g/D2,arb(1),5*g/(2*m)],
          [-96*w/Dl,-32*g*w/Dl,4*w/D2,arb(0),w/m],
          [3/g,arb(1),arb(0),arb(0),arb(0)]]
    P=arb_mat(5,5,[cols[j][i] for i in range(5) for j in range(5)])
    Pinv=P.inv()
    S=arb_mat(2,2,[1,0,5*g/(2*m),w/m]); Sinv=S.inv()
    return g,w,P,Pinv,S,Sinv

def kterms():
    r,G,A,u,v=sp.symbols('r G A u v')
    Kx=(-4*A**4 + 8*A**3*G*r - 4*A**3*r + A**3*v - 16*A**2*G**3 - 4*A**2*G**2*r**2 + 20*A**2*G**2 + 4*A**2*G*r**2 + 6*A**2*G*u - 8*A**2*G - 2*A**2*r**2*u + 4*A**2*u + 16*A*G**4*r - 28*A*G**3*r + 2*A*G**3*v - A*G**2*r**2*v - 6*A*G**2*r*u + 12*A*G**2*r + 2*A*G**2*v + 2*A*G*r**3*u - 4*A*G*r*u - 3*A*G*u*v + 3*A*r*u**2 - 16*G**6 + 40*G**5 + 2*G**4*r*v + 12*G**4*u - 32*G**4 - 4*G**3*r**2*u - 2*G**3*r*v - 16*G**3*u - G**3*v**2 + 8*G**3 + 4*G**2*r**2*u + 3*G**2*r*u*v + 4*G**2*u - 2*G*r**2*u**2 - 2*G*u**2 - u**3)
    return [(e,int(c)) for e,c in sp.Poly(Kx,r,G,A,u,v).terms()]

def fro(Mt):
    s=arb(0)
    for i in range(Mt.nrows()):
        for j in range(Mt.ncols()): s+=Mt[i,j]*Mt[i,j]
    return upper(s.sqrt())

def setup(Klo,Khi):
    m=enclose_m(Klo,Khi)
    g,w,P,Pinv,S,Sinv=basis(m)
    nv=5
    z=[plin(0,[P[i,j] for j in range(5)]) for i in range(5)]   # deviations (rho,g,a,u,v) as polys in c
    rho,gg,a,u,v=z
    N=[pscale(pmul(rho,rho),arb(-0.5)), {}, pscale(pmul(rho,a),arb(0.5)),
       padd(pmul(rho,u),pscale(pmul(gg,v),arb(-1))), pscale(pmul(rho,v),arb(-1.5))]
    Nh=[]
    for i in range(5):
        acc={}
        for k in range(5): acc=padd(acc,pscale(N[k],Pinv[i,k]))
        Nh.append(acc)
    # K(E+ + P c) - K0 ; K0 = K(m) exactly (m is the exact root; Kfun(m-ball) encloses it)
    E=[2*g,m,arb(0),arb(0),arb(0)]
    Xp=[padd(pconst(E[i],nv),z[i]) for i in range(5)]
    pw=[[pconst(1,nv)] for _ in range(5)]
    for i in range(5):
        for k in range(1,7): pw[i].append(pmul(pw[i][-1],Xp[i]))
    Kp={}
    for e,c in kterms():
        t=pconst(c,nv)
        for i in range(5):
            if e[i]: t=pmul(t,pw[i][e[i]])
        Kp=padd(Kp,t)
    # exact facts: constant term = K0 (dropped), linear terms vanish except w (dK(E+) is a left null vector of M)
    kw=Kp[(0,0,0,0,1)]
    R={k:vv for k,vv in Kp.items() if sum(k)>=2}
    Erho=Sinv*arb_mat([[1,0],[0,-1.5]])*S; Eg=Sinv*arb_mat([[0,-1],[0,0]])*S
    sym=lambda A: arb_mat(2,2,[A[0,0],(A[0,1]+A[1,0])/2,(A[0,1]+A[1,0])/2,A[1,1]])
    nu=lambda A: upper(((A[0,0]-A[1,1])*(A[0,0]-A[1,1])+(A[0,1]+A[1,0])*(A[0,1]+A[1,0])).sqrt())
    ske=lambda A: upper(abs(A[1,0]-A[0,1])/2)
    return dict(m=m,g=g,w=w,P=P,Pinv=Pinv,S=S,Sinv=Sinv,Nh=Nh,kw=kw,R=R,Kp=Kp,
                nuErho=nu(Erho),nuEg=nu(Eg),eErho=upper(ske(Erho)+nu(Erho)/2),eEg=upper(ske(Eg)+nu(Eg)/2),
                nErho=fro(Erho),nEg=fro(Eg),nsErho=fro(sym(Erho)),nsEg=fro(sym(Eg)))

def constants(D,L,Xb,Xi,ax,axi,Lx=None,Lxi=None,Wb=None):
    """All block-lemma constants; returns dict of floats (upper/lower bounds as indicated) and checks."""
    g,w,P=D['g'],D['w'],D['P']; L,Xb,Xi,ax,axi=map(arb,(L,Xb,Xi,ax,axi))
    out={}; ok={}
    # --- slaving of w: |w|(|kw|-|R1|) <= |R0|
    R=D['R']; R0={k:v for k,v in R.items() if k[4]==0}
    R1={tuple(list(k[:4])+[k[4]-1]):v for k,v in R.items() if k[4]>0}
    if Wb is None:
        Wb=arb('1e-6')
        for _ in range(40):
            s=[L,Xb,Xi,Xi,arb(Wb)]
            R1m=pmag(R1,s); kwlo=arb(abs(D['kw']).lower())
            if not kwlo>R1m: break
            wm=pmag(R0,s)/(kwlo-R1m)
            if wm<arb(Wb): break
            Wb=upper(wm*arb('1.05'))
    s=[L,Xb,Xi,Xi,arb(Wb)]
    out['W_b']=arb(Wb)
    den=upper(abs(D['kw']).lower()*1)-0  # placeholder
    kwlo=arb(abs(D['kw']).lower())
    R1m=pmag(R1,s); assert kwlo>R1m
    wmax=pmag(R0,s)/(kwlo-R1m); ok['w slaved inside |w|<=Wb']=bool(wmax<arb(Wb))
    C0=linfactor(R0,s); om0=max([upper(c) for c in C0[:4]],key=lambda x: float(x))/(kwlo-R1m)
    # derivative: |dw|(|kw|-sup|d_w R|) <= sum_j sup|d_j R| |dc_j|
    dwR=pmag(pderiv(R,4),s); assert kwlo>dwR
    om1=max([pmag(pderiv(R,j),s) for j in range(4)],key=lambda x: float(x))/(kwlo-dwR)
    s=[L,Xb,Xi,Xi,wmax]
    out.update(wmax=wmax,omega0=om0,omega1=om1)
    # --- sizes of rho, g on B
    rmax=sum([abs(P[0,j])*s[j] for j in range(5)],arb(0)); gmax=sum([abs(P[1,j])*s[j] for j in range(5)],arb(0))
    emax=upper(D['eErho']*rmax+D['eEg']*gmax)
    Emax=upper(D['nErho']*rmax+D['nEg']*gmax); sEmax=upper(D['nsErho']*rmax+D['nsEg']*gmax)
    Nh=D['Nh']
    nuL=pmag(Nh[0],s); nx=pmag(Nh[1],s)
    ok['B1 l-faces outward']=bool(g*L-nuL>0)
    ok['B2 x-faces inward']=bool(2*g*Xb-nx>0)
    axi_rate=g/2-sEmax; ok['B3 xi decays']=bool(axi_rate>0)
    out.update(rho_max=rmax,g_max=gmax,E_max=Emax,e_max=emax,nu_L=nuL,Nx_max=nx,a_xi=axi_rate)
    # --- cone
    tdw=om1*(1+ax+2*axi)
    t=[arb(1),ax,axi,axi,tdw]
    beta_l=dmag(Nh[0],s,t); beta_x=dmag(Nh[1],s,t)
    pr=abs(P[0,0])+abs(P[0,1])*ax+(abs(P[0,2])+abs(P[0,3]))*axi+abs(P[0,4])*tdw
    pg=abs(P[1,0])+abs(P[1,1])*ax+(abs(P[1,2])+abs(P[1,3]))*axi+abs(P[1,4])*tdw
    kc=upper(D['eErho']*pr+D['eEg']*pg)      # |d_c e . dc| <= kc |dl|   (angle equation)
    kE=upper(D['nErho']*pr+D['nEg']*pg)      # ||dE~|| <= kE |dl|        (xi cone)
    gl=g-beta_l
    ok['C0 growth g_l>0']=bool(gl>0)
    ok['C1 xi-cone']=bool(-axi_rate*axi+Xi*kE < axi*gl)
    ok['C2 x-cone']=bool(-2*g*ax+beta_x < ax*gl)
    out.update(beta_l=beta_l,beta_x=beta_x,pi_rho=pr,pi_g=pg,k_c=kc,k_E=kE,g_l=gl,G_l=g+beta_l)
    # --- integral Sigma = int (|l|+|x|+sqrt2|xi|+|w|) dt along any segment in B ending on l=-L
    Cl=linfactor(Nh[0],s); Cx=linfactor(Nh[1],s)
    nl=max(Cl,key=lambda x: float(x)); nxx=max(Cx,key=lambda x: float(x))
    theta=(1+om0)*(nl/g+nxx/(2*g)); assert theta<1
    Ixi=Xi/axi_rate
    H=(L/g+Xb/(2*g)+arb(2).sqrt()*Ixi)/(1-theta); Iw=om0*H; Sig=H+Iw
    Il=(L+nl*Sig)/g; Ix=(Xb+nxx*Sig)/(2*g)
    kj=[D['nuErho']*abs(P[0,j])+D['nuEg']*abs(P[1,j]) for j in range(5)]
    k1=max(kj,key=lambda x: float(x))
    intephi=kj[0]*Il+kj[1]*Ix+(kj[2]+kj[3])*Ixi+kj[4]*Iw
    Eexp=intephi.exp()
    out.update(I_l=Il,I_x=Ix,I_xi=Ixi,I_w=Iw,int_ephi=intephi)
    out.update(n_l=nl,n_x=nxx,Sigma=Sig,k1=k1,expk1Sigma=Eexp)
    # --- exit
    om_minus=w-emax; lam=(g**2/4+w**2).sqrt()
    xpmax=2*g*Xb+nx
    Q0=om_minus/(g*L+nuL)-Eexp*kc/gl
    Ax=ax+xpmax/(g*L-nuL); Axi=axi+(lam+Emax)*Xi/(g*L-nuL)
    out.update(omega_minus=om_minus,Q0=Q0,A_x=Ax,A_xi=Axi,xprime_max=xpmax)
    if Lx is not None:
        Q=Q0-arb(Lx)*Ax-arb(Lxi)*Axi
        Qp=(w+emax)/(g*L-nuL)+Eexp*kc/gl+arb(Lx)*Ax+arb(Lxi)*Axi
        out.update(Q=Q,q_phi=Q/Eexp,Q_plus=Qp,main_lo=om_minus/(g*L+nuL)); ok['Q>0']=bool(Q>0)
    return out,ok

if __name__=='__main__':
    a=sys.argv[1:]
    Klo,Khi=float(a[0]),float(a[1])
    pars=[float(x) for x in a[2:]] if len(a)>2 else [5e-3,2e-3,0.02,1.0,0.5,5.0,30.0]
    D=setup(Klo,Khi)
    print('m in',D['m'].str(10),' gamma',D['g'].str(10),' omega',D['w'].str(10),' kappa_w',D['kw'].str(8))
    out,ok=constants(D,*pars[:5],Lx=pars[5],Lxi=pars[6])
    for k,v in out.items(): print(f'  {k:14s} {v.str(6)}')
    for k,v in ok.items(): print(f'  CHECK {k:30s} {v}')
