"""FLOATING POINT: entrance of the normal families into the block B (piece 1 of the depth program).
For each point A(sigma) of the traced stable curve (extreme arc, Experiment 1 data) and its normal nu,
shoot d = 0, +-h along the normal, find the first time t0 after which the stable shot stays in
0.9*B = {|l|<=0.9L, |x|<=0.9Xb, |xi|<=0.9Xi}, and record at t0 the tangent dc/dd, d(phi)/dd (central differences),
the cone ratios |dx|/|dl|, |dxi|/|dl|, |dphi|/|dl|, and the deep half-width d1 = 0.5 L/|dl/dd| (the d-family with
|d - d_s| <= d1 stays in B at t0, to first order). The order n1 from which the block lemma applies is the smallest
n with d_n(sigma) <= d1 (order levels from Experiment 1).
Usage: python entrance_float.py DATADIR OUT.json K BRANCH [STRIDE]"""
import sys, json, numpy as np
from multiprocessing import Pool
from fcore import *
L,Xb,Xi=1e-3,1e-3,5e-3
def one(args):
    K,A0,nu=args
    M,P,Pi,S,(m,gam,om)=eigbasis(K); Ep=np.array([2*gam,m,0,0,0.]); Si=np.linalg.inv(S)
    res={}
    sols={}
    for h in (0.0,1e-10,-1e-10):
        A=A0+h*nu; X0,d0=germ(np.exp(A[0]),np.exp(A[1]),K)
        sols[h]=(shoot(X0,60,rtol=1e-13,atol=1e-16),np.sign(d0))
    sol0=sols[0.0][0]
    ts=np.linspace(0,min(45,sol0.t[-1]),4501)
    C=Pi@(sol0.sol(ts)-Ep[:,None]); xi=np.hypot(C[2],C[3])
    inB=(np.abs(C[0])<=0.9*L)&(np.abs(C[1])<=0.9*Xb)&(xi<=0.9*Xi)
    # first index after which inB holds up to t where |l| grows again (escape of the reference); require 2 time units of stay
    idx=None
    for i in range(len(ts)):
        if inB[i] and inB[i:i+200].all(): idx=i; break
    if idx is None: return dict(ok=False)
    t0=ts[idx]
    def cphi(h):
        sol,sg=sols[h]; X=sol.sol(t0); c=Pi@(X-Ep); ch=Si@(sg*X[3:5]); return c,np.arctan2(ch[1],ch[0])
    cp,pp=cphi(1e-10); cm,pm=cphi(-1e-10)
    dc=(cp-cm)/2e-10; dphi=((pp-pm+np.pi)%(2*np.pi)-np.pi)/2e-10
    dl=abs(dc[0])
    return dict(ok=True,t0=float(t0),dl=float(dc[0]),rx=float(abs(dc[1])/dl),rxi=float(np.hypot(dc[2],dc[3])/dl),
                rw=float(abs(dc[4])/dl),rphi=float(abs(dphi)/dl),d1=float(0.5*L/dl),xi0=float(xi[idx]),side=float(np.sign(dc[0])))
if __name__=='__main__':
    dd,out,K,br=sys.argv[1],sys.argv[2],float(sys.argv[3]),sys.argv[4]; stride=int(sys.argv[5]) if len(sys.argv)>5 else 4
    tr=np.load(f'{dd}/trace_K{K:g}_b{br}1.npz'); lv=np.load(f'{dd}/levels_K{K:g}_b{br}1.npz')
    rmin=tr['rmin']; idxs=[i for i in range(1,len(tr['A']),stride) if rmin[i]>0]   # extreme arc: stable shot keeps r>0
    with Pool(4) as pool: res=pool.map(one,[(K,tr['A'][i],tr['nu'][i]) for i in idxs])
    rows=[]
    for i,r in zip(idxs,res):
        if not r['ok']: rows.append(dict(i=i,ok=False)); continue
        dn=lv['dn'][min(i,len(lv['dn'])-1)]
        n1=next((n for n in range(len(dn)) if np.isfinite(dn[n]) and dn[n]<=r['d1']),None)
        if n1 is None and np.isfinite(dn[-1]):   # extrapolate with the depth ratio exp(-pi gamma/omega)
            m_,g_,o_=constants(K); q=np.exp(-np.pi*g_/o_); n1=int(len(dn)-1+np.ceil(np.log(r['d1']/dn[-1])/np.log(q)))
        r.update(i=i,n1=n1); rows.append(r)
    good=[r for r in rows if r['ok']]
    print(f"K={K} branch {br}: {len(good)}/{len(rows)} points; max |dx|/|dl|={max(r['rx'] for r in good):.3g} max |dxi|/|dl|={max(r['rxi'] for r in good):.3g} "
          f"max |dphi|/|dl|={max(r['rphi'] for r in good):.3g} max |dw|/|dl|={max(r['rw'] for r in good):.3g} min d1={min(r['d1'] for r in good):.3g} "
          f"max n1={max((r['n1'] for r in good if r['n1'] is not None),default=None)} t0 in [{min(r['t0'] for r in good):.1f},{max(r['t0'] for r in good):.1f}]")
    json.dump(rows,open(out,'w'),indent=0)
