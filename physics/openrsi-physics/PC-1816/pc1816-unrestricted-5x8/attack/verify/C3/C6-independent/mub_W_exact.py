"""Exact (sympy, Q(omega)) proof attempt of W = {I/3} for the 4-MUB configuration.
For a type-B word w and the 4-outcome POVM {a a^H, (2/3) s_j s_j^H} excluding it at I,
any traceless Y in C_w^* must satisfy Y a in span(m), Y s_j in span(n_j). Compute that linear
space L_w exactly; check PSD compressions on the 4 planes of w exactly; then check exactly that
the Y_w positively span the traceless Hermitian space (=> any G in W has Tr(DG)=0 for all traceless D)."""
import sympy as sp, itertools, json, sys
I=sp.I; om=sp.Rational(-1,2)+sp.sqrt(3)*I/2
def C(z): return sp.expand(sp.conjugate(z))
def red(z): return sp.nsimplify(sp.expand(z)) if False else sp.expand(z)
# Alice rays a = conj(phi) (unnormalised, entries in Z[omega])
PHI=[[ [1 if r==i else 0 for r in range(3)] for i in range(3)]]
for b in (0,1,2):
    PHI.append([[1, om**k, om**(2*k+b)] for k in range(3)])
RAY={(x,i):sp.Matrix([C(c) for c in PHI[x][i]]) for x in range(4) for i in range(3)}
def ip(u,v): return sp.expand((u.H*v)[0])
def iszero(z): return sp.simplify(sp.expand(z))==0
# special lines = conj(cross(a,b)) for rays of different classes (SIC type)
def perp2(a,b): return sp.Matrix([C(z) for z in a.cross(b)])
words=list(itertools.product(range(3),repeat=4))
# incidence: SIC vectors
sic=[]
for (x1,i1),(x2,i2) in itertools.combinations(sorted(RAY),2):
    if x1==x2: continue
    v=perp2(RAY[(x1,i1)],RAY[(x2,i2)])
    if not any(iszero(ip(v,u)*ip(u,v)-ip(v,v)*ip(u,u)) for u in sic): sic.append(v)
assert len(sic)==9
Z=[[k for k in RAY if iszero(ip(RAY[k],v))] for v in sic]
assert all(len(z)==4 and len({x for x,i in z})==4 for z in Z)
def perpbasis(n):
    cands=[sp.Matrix([C(z) for z in n.cross(e)]) for e in (sp.Matrix([1,0,0]),sp.Matrix([0,1,0]),sp.Matrix([0,0,1]))]
    cands=[c for c in cands if not all(iszero(t) for t in c)]
    b1=cands[0]
    for c in cands[1:]:
        if not all(iszero(t) for t in b1.cross(c)): return sp.Matrix.hstack(b1,c)
    raise Exception
# real parametrisation of traceless Hermitian Y: 8 params
syms=sp.symbols('t0:8',real=True)
def Ymat(t):
    return sp.Matrix([[t[0]+t[1], t[2]+I*t[3], t[4]+I*t[5]],
                      [t[2]-I*t[3], t[0]-t[1], t[6]+I*t[7]],
                      [t[4]-I*t[5], t[6]-I*t[7], -2*t[0]]])
def vec(Y):  # inverse of Ymat for traceless Hermitian
    return [sp.re(Y[0,0]+Y[1,1])/2, sp.re(Y[0,0]-Y[1,1])/2, sp.re(Y[0,1]), sp.im(Y[0,1]), sp.re(Y[0,2]), sp.im(Y[0,2]), sp.re(Y[1,2]), sp.im(Y[1,2])]
out=[]; Ylist=[]
Ysym=Ymat(syms)
for wd in words:
    rays_w=[RAY[(x,wd[x])] for x in range(4)]
    conc=[j for j,z in enumerate(Z) if sum((x,wd[x]) in z for x in range(4))>=3]
    if any(all((x,wd[x]) in Z[j] for x in range(4)) for j in conc): continue  # type A
    j0=conc[0]; p0=Z[j0]
    x4=[x for x in range(4) if (x,wd[x]) not in p0][0]
    l4p0=[i for (x,i) in p0 if x==x4][0]
    k=[i for i in range(3) if i!=wd[x4] and i!=l4p0][0]
    a=RAY[(x4,k)]; m=RAY[(x4,wd[x4])]
    S=[sic[j] for j in range(9) if (x4,k) in Z[j]]
    assert len(S)==3
    # POVM check exactly: a a^H/|a|^2 + (2/3) sum s s^H/|s|^2 == I, and each element kills wd
    P=a*a.H/ip(a,a)+sum((s*s.H/ip(s,s) for s in S),sp.zeros(3))*sp.Rational(2,3)
    assert all(iszero(z) for z in (P-sp.eye(3))), 'POVM'
    assert any(iszero(ip(r,a)) for r in rays_w) and all(any(iszero(ip(r,s)) for r in rays_w) for s in S)
    # linear conditions: Y a parallel m ; Y s parallel n_j (n_j the unique ray of wd orthogonal to s)
    eqs=[]
    def par(u,v):  # u parallel v  <=> conj(u x v)=0  (complex) -> real eqs
        cr=u.cross(v)
        for z in cr:
            z=sp.expand(z); eqs.append(sp.re(z)); eqs.append(sp.im(z))
    par(Ysym*a,m)
    for s in S:
        ns=[r for r in rays_w if iszero(ip(r,s))]; assert len(ns)==1
        par(Ysym*s,ns[0])
    A,_=sp.linear_eq_to_matrix([sp.expand(e) for e in eqs],syms)
    A=A.applyfunc(sp.nsimplify)
    ns_=A.nullspace()
    dimL=len(ns_)
    rec={'word':wd,'dimL':dimL}
    if dimL==1:
        Y=Ymat(list(ns_[0]))
        # orient: check PSD compressions on the 4 planes for +Y or -Y
        ok={}
        for sgn in (1,-1):
            good=True
            for r in rays_w:
                Bm=perpbasis(r); Cm=(Bm.H*(sgn*Y)*Bm).applyfunc(sp.expand)
                tr=sp.simplify(Cm[0,0]+Cm[1,1]); de=sp.simplify(sp.expand(Cm.det()))
                if not (tr>=0 and de>=0): good=False
            ok[sgn]=good
        rec['psd_plus']=ok[1]; rec['psd_minus']=ok[-1]
        if ok[1] or ok[-1]:
            Ylist.append((1 if ok[1] else -1)*Y)
    out.append(rec)
    print(rec,flush=True)
json.dump(out,open('W_exact_faces.json','w'),default=str)
print('type-B words processed:',len(out),' dimL values:',sorted(set(r['dimL'] for r in out)),' with valid signed Y:',len(Ylist))
# positive spanning, exact: for each of 16 directions +-e_k find nonneg combination (numerical LP to pick support,
# then exact solve on that support and check positivity)
import numpy as np
from scipy.optimize import linprog
V=[ [sp.nsimplify(sp.simplify(c)) for c in vec(Y)] for Y in Ylist]
Vn=np.array([[float(c) for c in v] for v in V]).T
allok=True
for kk in range(8):
    for sgn in (1,-1):
        b=np.zeros(8); b[kk]=sgn
        r=linprog(np.ones(Vn.shape[1]),A_eq=Vn,b_eq=b,bounds=(0,None),method='highs')
        if r.status!=0: allok=False; print('no combination for',kk,sgn); continue
        supp=[j for j in range(Vn.shape[1]) if r.x[j]>1e-9]
        M=sp.Matrix([[V[j][i] for j in supp] for i in range(8)])
        bb=sp.Matrix([sgn if i==kk else 0 for i in range(8)])
        sol=M.gauss_jordan_solve(bb)[0]
        sol=sol.subs({s:0 for s in sol.free_symbols})
        sol=[sp.simplify(z) for z in sol]
        if not all(z>=0 for z in sol) or any(sp.simplify(z)!=0 for z in (M*sp.Matrix(sol)-bb)): allok=False; print('exact check failed',kk,sgn,sol)
print('EXACT: traceless face elements positively span all 16 directions +-e_k:',allok)
