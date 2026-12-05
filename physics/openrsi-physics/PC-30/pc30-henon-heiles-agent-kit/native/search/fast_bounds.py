"""Screen a proposed certificate with native integer Taylor arithmetic. The official checker runs separately."""
import argparse
import ctypes as ct
from fractions import Fraction
import json
import os
from pathlib import Path
from multiprocessing import Pool
from time import monotonic
from resolution import check

_lib=ct.CDLL(str(Path(__file__).with_name('fixed96.so' if os.environ.get('HH_SEARCH_FIXED96')=='1' else 'fixed_cross.so').resolve()))
_buf=ct.POINTER(ct.c_char)
_lib.hh_series.argtypes=[ct.c_int]*4+[ct.c_char_p,ct.c_int,_buf]
_lib.hh_time_poly.argtypes=[ct.c_int]*3+[ct.c_char_p,_buf]
class Native(check.Engine):
    def kernel(self,mode,values,count):
        if self.Q>110 or any(v.bit_length()>116 for v in values):return None
        src=b''.join(v.to_bytes(16,'little',signed=True) for v in values)
        dest=ct.create_string_buffer(count*16)
        if not _lib.hh_series(self.Q,self.d,self.n,mode,src,len(values),dest):return None
        b=dest.raw
        return [int.from_bytes(b[i:i+16],'little',signed=True) for i in range(0,len(b),16)]
    def pack(self,S):
        return [w for x,r in S for w in [*x,r]]
    def unpack(self,v):
        n=self.d+2
        return [(v[k:k+n-1],v[k+n-1]) for k in range(0,len(v),n)]
    def step(self,S,X,H,D):
        vv=self.kernel(0,self.pack(S)+[v for z in D for v in z]+[H,*self.hpow_iv(H,self.n+1)],4*(self.d+2))
        if vv is None:return super().step(S,X,H,D)
        self.steps+=1;return self.unpack(vv)
    def taylor_tm(self,S):
        n=self.n+1;vv=self.kernel(1,self.pack(S),4*n*(self.d+2))
        if vv is None:return super().taylor_tm(S)
        a=self.unpack(vv)
        return tuple(a[k*n:(k+1)*n] for k in range(4))
    def taylor_iv_top(self,D):
        vv=self.kernel(2,[v for z in D for v in z],8)
        if vv is None:return super().taylor_iv_top(D)
        return list(zip(vv[::2],vv[1::2]))

    def crossing(self,S,X,H,D):
        if self.Q>110:return super().crossing(S,X,H,D)
        if D[2][0]<=0 or X[0][1]>=0:return super().crossing(S,X,H,D)
        C=self.taylor_tm(S);R=self.taylor_iv_top(D);hp=(0,self.hpow_iv(H,self.n+1)[1]);rem=[self.imul(z,hp) for z in R]
        xl,xh=self.frange(X[0]);pl,ph=self.frange(X[2]);t0=-.5*(xl+xh)/(.5*(pl+ph))
        words=[v for part in C[0] for v in part[0]]+[int(t0*self.ONE)]
        if any(v.bit_length()>116 for v in words):return super().crossing(S,X,H,D)
        src=b''.join(v.to_bytes(16,'little',signed=True) for v in words)
        out=ct.create_string_buffer(16*self.D1)
        if not _lib.hh_time_poly(self.Q,self.d,self.n,src,out):return super().crossing(S,X,H,D)
        self.steps+=1;b=out.raw;T=[int.from_bytes(b[k:k+16],'little',signed=True) for k in range(0,len(b),16)]
        def at(component,t):
            return self.tm_add_iv(self.horner_tm(C[component],t),rem[component])
        xl,xh=self.tm_range(at(0,(T,0)));delta=4*((max(abs(xl),abs(xh))<<self.Q)//D[2][0])+64
        for _ in range(5):
            lo=([T[0]-delta]+T[1:],0);hi=([T[0]+delta]+T[1:],0)
            if self.tm_range(lo)[0]>=0 and self.tm_range(hi)[1]<=H and self.tm_range(at(0,lo))[1]<0 and self.tm_range(at(0,hi))[0]>0:
                bracket=(T,delta)
                return at(1,bracket),at(3,bracket)
            delta*=8
        raise check.Fail("could not bracket the crossing time")

def init(c):
    check._init_worker(c)
    check._G['eng']=Native(c['bits'],c['deg'],c['order'],c['E'])

def screen(c,path,workers,subset=None,cached=None):
    t=monotonic();tasks=[]
    for side in [None,'L','R','T','B','C']:
        for i in range(len(c['hsets'])):
            if subset is not None and i not in subset:continue
            targets=[a for a,b in c['edges'] if b==i] if side is None else [b for a,b in c['edges'] if a==i]
            if targets:tasks.append((len(tasks),i,side,targets))
    records={};by_name={}
    out=Path(path)
    if cached is not None:
        by_name=json.loads(Path(cached).read_text())['tasks']
    todo=[]
    for t0 in tasks:
        key=f'{t0[1]}:{t0[2]}'
        if key in by_name:records[key]=by_name[key]
        else:todo.append(t0)
    bad=[]
    with Pool(workers,initializer=init,initargs=(c,)) as pp:
        for i,rr,ni,work in pp.imap_unordered(check._safe_task,todo):
            item=tasks[i]
            key=f'{item[1]}:{item[2]}'
            records[key]=[rr,ni,work]
            for a,r in rr.items():
                if not r[0]:
                    bad.append((item[1],item[2],a,r[2]));print('failed',bad[-1],flush=True)
            if len(records)%100==0:
                out.write_text(json.dumps(dict(tasks=records)));print('completed',len(records),'/',len(tasks),'wall',round(monotonic()-t),flush=True)
    out.write_text(json.dumps(dict(tasks=records)));print('native task screen',len(records),'failures',len(bad),'wall',round(monotonic()-t),flush=True)
    return bad
def crosscheck(c):
    from random import Random
    rng=Random(7231);A=check.Engine(c['bits'],c['deg'],c['order'],c['E']);B=Native(c['bits'],c['deg'],c['order'],c['E']);h=check.fx_floor(c['step'],A.Q)
    for j in range(28):
        p=c['hsets'][rng.randrange(len(c['hsets']))];sg=rng.choice([-1,1]);side=rng.choice(['L','R','T','B','C']);k=rng.choice([4,41,1276,256*1024]);i=rng.randrange(k)
        v=[check._edge_point(p,side,Fraction(2*q,k)-1) for q in [i,i+1]]
        tm=[([check.fx_floor((x+y)/2,A.Q),check.fx_floor((y-x)/2,A.Q)]+[0]*(A.d-1),2) for x,y in zip(*v)]
        S=A.initial_state(*tm);X=[A.tm_range(x) for x in S];D=A.picard(X,h)
        assert A.taylor_tm(S)==B.taylor_tm(S)
        assert A.taylor_iv_top(D)==B.taylor_iv_top(D)
        assert A.step(S,X,h,D)==B.step(S,X,h,D)
        u=A.poincare(*tm,h,40);w=B.poincare(*tm,h,40)
        assert u==w,(j,u,w)
    print('all 28 complete first-return Taylor models agree coefficient by coefficient',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate');p.add_argument('--workers',type=int,default=1);p.add_argument('--out');p.add_argument('--indices',type=int,nargs='+');p.add_argument('--compare',action='store_true');a=p.parse_args();c=check.load(a.certificate)
    if a.compare:crosscheck(c)
    if a.out:screen(c,a.out,a.workers,a.indices)
