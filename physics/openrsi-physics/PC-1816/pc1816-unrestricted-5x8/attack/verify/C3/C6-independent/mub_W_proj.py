"""(c) projective Bob bases at G=I; (d) W={I/3}: dual faces F_w at I and support-function SDPs."""
import numpy as np, itertools, json, sys, time
import cvxpy as cp
from scipy.optimize import minimize, linprog
sys.path.insert(0,'.')
from mub_struct import PHI, build, special_lines
rays=build(PHI); sp=special_lines(rays)
R={(x,i):a for (x,i,a) in rays}
words=list(itertools.product(range(3),repeat=4))
S=json.load(open('struct.json')); wt=S['wtype']
def perpB(a):
    u,s,vh=np.linalg.svd(a.conj().reshape(1,3)); B=vh[1:].conj().T
    assert np.allclose(a.conj()@B,0); return B
PB={k:perpB(a) for k,a in R.items()}
rng=np.random.default_rng(12345)

def projective():
    # exact criterion for 3 distinct rays n1,n2,n3: ONB with v_k ⟂ n_k exists iff
    # exists unit v in n3^perp with <n1,v><v,n2> = <n1,n2>; Bloch form r.t = tau, |r|=1.
    sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]])]
    worst=np.inf; out=[]
    for wd in words:
        for trip in itertools.combinations(range(4),3):
            for perm in itertools.permutations(trip):
                n1,n2,n3=[R[(x,wd[x])] for x in perm]
                B=PB[(perm[2],wd[perm[2]])]   # ONB of n3^perp
                q1=B.conj().T@n1; q2=B.conj().T@n2
                gam=np.vdot(n1,n2); t=np.array([q1.conj()@s@q2 for s in sig])
                tau=2*gam-np.vdot(q1,q2)
                M=np.array([t.real,t.imag]); rhs=np.array([tau.real,tau.imag])
                r0,res,rk,sv=np.linalg.lstsq(M,rhs,rcond=None)
                resid=np.linalg.norm(M@r0-rhs)
                ok = resid<1e-9 and np.linalg.norm(r0)<=1+1e-12
                out.append(ok)
                worst=min(worst, np.linalg.norm(r0) if resid<1e-9 else np.inf)
    print('projective (criterion): any ONB excluding a word?',any(out),' min |r0| over all word-triples:',worst)
    # independent numerical check: minimize sum_k |<n_{c(k)},v_k>|^2 over U(3), all plane assignments
    best=np.inf
    def unit(p):
        H=np.zeros((3,3),complex); iu=np.triu_indices(3,1)
        H[np.diag_indices(3)]=p[:3]; H[iu]=p[3:6]+1j*p[6:9]; H=H+np.triu(H,1).conj().T
        ev,V=np.linalg.eigh(H); return V@np.diag(np.exp(1j*ev))@V.conj().T
    for wd in words:
        ns=[R[(x,wd[x])] for x in range(4)]
        for assign in itertools.combinations_with_replacement(range(4),3):
            f=lambda p: sum(abs(np.vdot(ns[assign[k]],unit(p)[:,k]))**2 for k in range(3))
            for s in range(3):
                r=minimize(f,rng.normal(size=9)*2,method='BFGS',options={'gtol':1e-10})
                best=min(best,r.fun)
    print('projective (numerical, 81 words x 20 plane-assignments x 3 starts): min residual',best)

def Wcheck():
    # I in C_w for all words (primal margin), and faces F_w = {Y in C_w^*, TrY=0}
    def Cw_margin(wd,G):
        X=[cp.Variable((2,2),hermitian=True) for x in range(4)]; lam=cp.Variable()
        Sg=sum(PB[(x,wd[x])]@X[x]@PB[(x,wd[x])].conj().T for x in range(4))
        cons=[Xk>>0 for Xk in X]+[Sg - lam*G >> 0, cp.real(cp.trace(Sg))==np.real(np.trace(G))]
        p=cp.Problem(cp.Maximize(lam),cons); p.solve(solver=cp.CLARABEL); return lam.value
    marg=[Cw_margin(wd,np.eye(3)) for wd in words]
    print('I in C_w: min over words of max lambda_min(S)/1 (=1 iff I in C_w):',min(marg))
    Ys=[]; facedim={}
    for k,wd in enumerate(words):
        found=[]
        for trial in range(12):
            M=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); M=M+M.conj().T
            Y=cp.Variable((3,3),hermitian=True)
            cons=[cp.real(cp.trace(Y))==0, Y<<np.eye(3), Y>>-np.eye(3)]
            cons+=[PB[(x,wd[x])].conj().T@Y@PB[(x,wd[x])]>>0 for x in range(4)]
            p=cp.Problem(cp.Maximize(cp.real(cp.trace(M@Y))),cons)
            try: p.solve(solver=cp.CLARABEL)
            except Exception:
                p.solve(solver=cp.SCS,eps=1e-9,max_iters=200000)
            if p.value is not None and p.value>1e-6: found.append(Y.value)
        if found:
            A=np.array([np.concatenate([f.real.ravel(),f.imag.ravel()]) for f in found])
            sv=np.linalg.svd(A,compute_uv=False); dim=int((sv>1e-5*sv[0]).sum())
        else: dim=0
        facedim.setdefault(wt[k],[]).append(dim); Ys+=found
    np.save('face_samples.npy',np.array(Ys)); json.dump(facedim,open('facedim.json','w'))
    print('face dimension (numerical rank of sampled traceless Y in C_w^*) by word type:',
          {t:sorted(set(v)) for t,v in facedim.items()})
    # positive spanning of traceless space: LP for +-basis directions
    basis=[]
    for i in range(3):
        for j in range(i+1,3):
            E=np.zeros((3,3),complex); E[i,j]=E[j,i]=1; basis.append(E)
            E=np.zeros((3,3),complex); E[i,j]=-1j; E[j,i]=1j; basis.append(E)
    basis.append(np.diag([1,-1,0]).astype(complex)); basis.append(np.diag([1,1,-2]).astype(complex)/np.sqrt(3))
    vec=lambda Y: np.array([np.real(np.trace(Y@Bk)) for Bk in basis])
    Mat=np.array([vec(Y) for Y in Ys]).T
    ok=True
    for k in range(8):
        for sgn in (1,-1):
            r=linprog(np.zeros(Mat.shape[1]),A_eq=Mat,b_eq=sgn*np.eye(8)[k],bounds=(0,None),method='highs')
            ok&=(r.status==0)
    print('sampled face elements positively span the traceless space (=> tangent cone of W at I/3 is {0}):',ok, ' #Y:',len(Ys))
    # independent support-function SDP with SCS: max t s.t. I/3 + tD in C_w for all 81 words
    def tmax(D,solver):
        t=cp.Variable(); cons=[]
        for wd in words:
            X=[cp.Variable((2,2),hermitian=True) for x in range(4)]
            cons+=[Xk>>0 for Xk in X]
            cons.append(sum(PB[(x,wd[x])]@X[x]@PB[(x,wd[x])].conj().T for x in range(4))==np.eye(3)/3+t*D)
        p=cp.Problem(cp.Maximize(t),cons+[t<=1])
        try: p.solve(solver=solver)
        except Exception: p.solve(solver=cp.SCS,eps=1e-8,max_iters=100000)
        return t.value
    vals=[]
    for trial in range(10):
        D=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); D=D+D.conj().T; D-=np.trace(D)/3*np.eye(3); D/=np.linalg.norm(D)
        vals.append(tmax(D,cp.SCS))
    print('support SDP (SCS), 10 random traceless unit D: max t =',np.round(vals,5))
    vals2=[tmax(sg*Bk/np.linalg.norm(Bk),cp.CLARABEL) for Bk in basis for sg in (1,-1)]
    print('support SDP (Clarabel), 16 basis directions: max t =',np.round(vals2,6))
    return Ys

if __name__=='__main__':
    t0=time.time()
    if 'skipproj' not in sys.argv: projective(); print('t=%.1f'%(time.time()-t0))
    Wcheck(); print('t=%.1f'%(time.time()-t0))
