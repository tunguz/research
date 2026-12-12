"""Rational primal and dual checks for a pair of words at a fixed H51 marginal."""
from itertools import combinations, product
from math import isfinite

D=1<<40
I_SCALE=1<<20
WORDS=list(product(range(3),repeat=6))
PAIR={pair:i for i,pair in enumerate(combinations(range(18),2))}


def required(ok, message):
    if not ok: raise ValueError(message)


def rotate(w):
    return (w//243)*243+(w%3)*81+(w%243)//3


def orbit(a,b,cyclic):
    out=set()
    for _ in range(5 if cyclic else 1):
        out.add(tuple(sorted((a,b))));a,b=rotate(a),rotate(b)
    return sorted(out)


def eligible(a,b):
    left=[3*i+j for i,j in enumerate(WORDS[a])]
    right=[3*i+j for i,j in enumerate(WORDS[b])]
    return (sorted({PAIR[tuple(sorted((x,y)))] for x in left for y in right if x!=y}),
            sorted(set(left)&set(right)))


def dot(h,row):
    v=sum(a*b for a,b in zip(h,row[:9])); error=sum(abs(x) for x in h)*row[9]
    return (v-error,v+error)


def verify_dual(table, state, m, a, b, h):
    required(len(h)==9 and all(type(v) is int for v in h), "bad dual")
    required(dot(h,state)[1]<0,"dual does not separate marginal")
    lines,planes=eligible(a,b)
    for i in lines:
        required(dot(h,table[i])[0]>=0,"negative line value")
    for p in planes:
        u,v,r,t=[dot(h,table[153+p*m+j]) for j in range(4)]
        xr=(2*r[0]-u[1]-v[1],2*r[1]-u[0]-v[0])
        yr=(2*t[0]-u[1]-v[1],2*t[1]-u[0]-v[0])
        required(min(u[0],v[0])>=0 and 4*u[0]*v[0]>=max(map(abs,xr))**2+max(map(abs,yr))**2,
                 "indefinite plane restriction")


def residual_ok(table,state,correct,weights,slack,Y):
    # All v centres and error radii have denominator D. Y represents a
    # rational left inverse scaled by I_SCALE. Correcting the nine strictly
    # positive reserve weights absorbs the full interval residual.
    if len(correct)!=9 or len(set(correct))!=9 or len(Y)!=9 or slack<=0:return False
    ynorm=0
    for i,y in enumerate(Y):
        if len(y)!=9:return False
        ynorm=max(ynorm,sum(map(abs,y)))
        err=0
        for j,c in enumerate(correct):
            lo,hi=dot(y,table[c])
            val=D*I_SCALE if i==j else 0
            err+=max(abs(lo-val),abs(hi-val))
        if 2*err>=D*I_SCALE:return False
    res=[x*D for x in state[:9]]; error=state[9]*D
    for c,x in weights:
        col=table[c]
        for k in range(9):res[k]-=col[k]*x
        error+=col[9]*abs(x)
    return 2*(max(map(abs,res))+error)*ynorm < slack*I_SCALE*D


def verify_primal(table,state,m,a,b,proof):
    lines,planes=eligible(a,b)
    reserve,w,pblocks,slack=proof
    required(type(slack) is int and slack>0 and len(set(reserve))==9,"bad reserve")
    allowed=set(lines)|{153+p*m+k for p in planes for k in range(m)}
    required(all(type(c) is int and c in allowed for c in reserve) and len(reserve)==9,"ineligible reserve")
    required(all(type(c) is int and c in lines and type(x) is int and x>=0 for c,x in w),"invalid line weight")
    weights=[(j,slack) for j in reserve]+list(w)
    for p,A,B,X,Y in pblocks:
        required(all(type(v) is int for v in (p,A,B,X,Y)),"plane coefficients and ID must be integers")
        required(p in planes and min(A,B)>=0 and A*B>=X*X+Y*Y,"invalid plane weight")
        start=153+p*m
        weights += [(start,A-X-Y),(start+1,B-X-Y),(start+2,2*X),(start+3,2*Y)]
    # The inverse is a discovery hint. Derive it afresh and check it using
    # only integer arithmetic (the verifier never trusts the numerical inverse).
    M=[[table[c][k]/D for c in reserve]+[float(i==k) for i in range(9)] for k in range(9)]
    for i in range(9):
        j=max(range(i,9), key=lambda j:abs(M[j][i]))
        M[i],M[j]=M[j],M[i]
        required(abs(M[i][i])>1e-16,"singular proposed correction basis")
        pivot=M[i][i]
        M[i]=[x/pivot for x in M[i]]
        for j in range(9):
            if j!=i:
                factor=M[j][i]
                M[j]=[x-factor*y for x,y in zip(M[j],M[i])]
    required(all(isfinite(x) for r in M for x in r),"nonfinite inverse proposal")
    iy=[[round(x*I_SCALE) for x in r[9:]] for r in M]
    required(residual_ok(table,state,reserve,weights,slack,iy),"could not correct primal residual")


class Oracle:
    """Use a second-order cone solver to propose witnesses, then check them exactly."""
    def __init__(self,table,state,mesh):
        import numpy as np, clarabel
        self.table,self.state,self.m=table,state,mesh
        self.cols=np.asarray([row[:9] for row in table])/D
        self.g=np.asarray(state[:9])/D
        self.settings=clarabel.DefaultSettings()
        self.settings.verbose=False
        self.settings.tol_gap_abs=self.settings.tol_gap_rel=self.settings.tol_feas=1e-10
        self.settings.max_iter=180

    def solve(self,a,b,want):
        import numpy as np, scipy.linalg as la, scipy.sparse as sp, clarabel
        lines,planes=eligible(a,b)
        candidates=lines+[153+p*self.m+i for p in planes for i in range(4)]
        reserve=[]
        if want=='positive':
            if len(candidates)<9:return None
            _,r,idx=la.qr(self.cols[candidates].T,mode='economic',pivoting=True)
            if abs(r[8,8])<1e-11:return None
            reserve=[candidates[i] for i in idx[:9]]
        columns=list(self.cols[lines])
        for p in planes:
            u,v,s,t=self.cols[153+p*self.m:157+p*self.m]
            mid=(u+v)/2
            columns.extend([mid,(u-v)/2,s-mid,t-mid])
        A=np.array(columns).T
        n=A.shape[1]
        eq=sp.vstack([sp.csc_matrix(A),-sp.eye(n,format='csc')],format='csc')
        cones=[clarabel.ZeroConeT(9)]
        if lines:cones.append(clarabel.NonnegativeConeT(len(lines)))
        cones.extend(clarabel.SecondOrderConeT(4) for _ in planes)
        for slack in ([1<<18,1<<12] if want=='positive' else [0]):
            target=self.g if not reserve else self.g-slack/D*np.sum(self.cols[reserve],axis=0)
            pr=clarabel.DefaultSolver(sp.csc_matrix((n,n)),np.zeros(n),eq,np.r_[target,np.zeros(n)],cones,self.settings)
            sol=pr.solve()
            if want=='negative':
                z=np.array(sol.z[:9]);gx=self.g@z
                if gx>=0: return None
                z[:3]-=gx/4
                for scale in (1000000,1000000000):
                    h=[int(x) for x in np.rint(z/max(abs(z))*scale)]
                    try:verify_dual(self.table,self.state,self.m,a,b,h)
                    except ValueError:continue
                    return h
                return None
            if str(sol.status) not in ('Solved','AlmostSolved'):continue
            x=sol.x
            wl=[[l,max(0,round(x[i]*D))] for i,l in enumerate(lines)]
            blocks=[]
            for i,p in enumerate(planes):
                off=len(lines)+4*i
                t,dx,dy,dz=x[off:off+4]
                aa,bb,xx,yy=[round(v*D/2) for v in (t+dx,t-dx,dy,dz)]
                aa=max(0,aa);bb=max(0,bb)
                adjust=1
                while aa*bb<xx*xx+yy*yy:
                    aa+=adjust;bb+=adjust;adjust*=2
                blocks.append([p,aa,bb,xx,yy])
            proof=[reserve,wl,blocks,slack]
            try:verify_primal(self.table,self.state,self.m,a,b,proof)
            except (ValueError,la.LinAlgError):continue
            return proof
        return None
