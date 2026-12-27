"""Recheck dyadic candidates on the entire rectangular system by integer accumulation."""
from matrix import Q,np,check,MU,R,T,S,DEN,PTR,I,HERE,SPECS,layout,native,PARAM,PIN,tensors,sha256
from pathlib import Path
import time,argparse,json

def err(rows,loss,H):
    # One bound for both components of the complex column, by frequency.
    # 8 >= sqrt(2)/(1-4/5). c_out/c_in <= 4. DEN/S=4.
    sums=0
    for f,m,j,i in rows:
        if i:continue
        z=max(MU*(j+1),Q(m,2))
        sums+=-(-Q(8*4*(DEN//S)*H[f])/z//1)
    e=[int(sums)*(int(l)+4) for l in loss]
    if len(H)==4:e[rows.index(PARAM)]=sum(H[f] for f,m,j,p in rows)
    return np.asarray(e,dtype=np.int64)

def dot(folder,a,q,p,w,e,jobs,count):
    n,r=a.shape
    check(q.shape==(n,n) and p.shape==e.shape==(n,) and w.shape==(r,),'shape')
    inputs=[w,a,e,q,p]
    for v,t in zip(inputs,[np.int32,np.int64,np.int64,np.int32,np.int32],strict=True):
        check(v.flags.c_contiguous and v.dtype==t,'native array')
    lib=native(folder,'dot')
    lib.verify.argtypes=[I]*3+[PTR]*6+[I]
    vals=np.zeros((count,6),dtype=np.int64)
    rc=lib.verify(jobs,n,r,*(x.ctypes.data for x in inputs),vals.ctypes.data,count)
    check(rc==0,'integer product range')
    return vals

def run(folder,jobs,tag,count=None):
    start=time.monotonic()
    M,N,H=SPECS[tag]
    rows,n,_=layout(M,N,H)
    a,q,p,loss=[np.load(folder/(f+'.npy'),mmap_mode='r') for f in ['block','proposal','p','loss']]
    check(a.shape==(n,len(rows)) and loss.shape==(n,) and min(loss)>=0,'matrix')
    weights=np.asarray([H[f]for f,_,_,_ in rows],dtype=np.int32)
    e=err(rows,loss,H)
    print('checking',tag,n,len(rows),max(loss),max(e),flush=True)
    vals=dot(folder,a,q,p,weights,e,jobs,n if count is None else count)
    cols=[[int(x) for x in v]for v in vals]
    bad=max(range(len(cols)),key=lambda k:sum(cols[k][:3]))
    delta=sum(cols[bad][:3])
    cap,raw=[max(c[j] for c in cols) for j in (3,4)]
    print('checked',tag,len(cols),round(time.monotonic()-start,2),'worst',bad,rows[bad],
          [x/2**40 for x in (*cols[bad][:3],delta,cap,raw)],'operations',sum(x[5]for x in cols),flush=True)
    np.save(folder/'verified.npy',vals)
    if count is not None:return
    check(delta<1<<40,'finite inverse')
    report=dict(system=tag,source=PIN,mu=str(MU),time=str(T),space=str(R),cut=[M,N],
                weights=list(H),columns=n,rows=len(rows),gauge_slot=rows.index(PARAM) if len(H)==4 else None,
                worst=bad,coordinate=rows[bad],recurrence=int(max(loss))+4,
                terms=[str(Q(x,2**40))for x in cols[bad][:3]],defect=str(Q(delta,2**40)),
                candidate=str(Q(raw,2**40)),candidate_over_weight=str(Q(cap,2**40)),
                products=sum(v[-1] for v in cols),hash=sha256(vals.tobytes()).hexdigest(),
                kernels=tensors(len(H)))
    (folder/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('folder',type=Path)
    ap.add_argument('tag',choices=SPECS)
    ap.add_argument('--workers',type=int,default=16)
    ap.add_argument('--count',type=int)
    args=ap.parse_args()
    run(args.folder,args.workers,args.tag,args.count)
