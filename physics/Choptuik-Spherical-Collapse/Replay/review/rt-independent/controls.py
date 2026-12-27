"""Optional independent exact checks on the full inverse matrices."""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma,sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent/'inverse'))
import matrix as m
from test_inverse import wt,full_controls

def scalar(block,rows):
    """Difference the source before solving. Use an explicit alternating sum."""
    v=m.data()
    result={}
    for d in range(4):
        h=2 if not d else 1
        for f in range(int(d==3),41,2):
            def raw(a,k,i):
                return Q(v[a][f][k][i],2**70) if k<=100 else Q(0)
            def division(k,i):
                if k%2 or not d:return Q(0)
                def numerator(n):
                    if d==1:return raw(0,n,i)+2*raw(1,n,i)
                    if d==2:return -raw(0,n,i)
                    return 2*raw(3,n,i)
                return 2*sum((-1)**j*numerator(n) for j,n in enumerate(range(k+1,101,2)))
            x=y=Q(0)
            b=Q(f,2)
            for k in range(101-h,-1,-h):
                a=m.MU*(k+1)
                e=m.MU*(k+h-1)
                p,q=[(k+1)*raw(d,k,i)+(k+h-1)*raw(d,k+h,i)+division(k,i)-division(k+h,i)
                     for i in (0,1)]
                p,q=p-e*x-b*y,q-e*y+b*x
                x,y=(a*p+b*q)/(a*a+b*b),(a*q-b*p)/(a*a+b*b)
                result[d,f,k,0]=x*wt(f,k)
                if f:result[d,f,k,1]=y*wt(f,k)
                else:m.check(y==0,'real scalar')
    r=block[rows.index(m.PARAM)]
    for j,key in enumerate(rows):
        m.check(abs(result.get(key,Q(0))-Q(int(r[j]),m.DEN))<=Q(1,2*m.DEN),('scalar',key))
    print('PASS_DIRECT_SCALAR',len(rows),flush=True)

def full_products(folder,tag):
    rows,n,_=m.layout(*m.SPECS[tag])
    H=[m.SPECS[tag][-1][d] for d,f,k,i in rows]
    block,q,p=[np.load(folder/(x+'.npy'),mmap_mode='r')for x in ('block','proposal','p')]
    if tag=='primary':scalar(block,rows)
    record=np.frombuffer(lzma.decompress((m.HERE/(tag+'.xz')).read_bytes()),dtype='<i8').reshape(n,6)
    # Three selection criteria. The last two may select the same inverse column.
    selected={int(record[:,4].argmax()),int(record[:,:3].sum(axis=1).argmax()),
              max(range(n),key=lambda j:Q(int(record[j,3]),2**40-sum(map(int,record[j,:3]))))}
    base=1<<27
    for j in sorted(selected):
        # Dense integer products using a quotient and a remainder, without rounding.
        # Each limb has magnitude <= 2^27, all partial sums are below 2^58.
        m.check(sum(map(abs,map(int,q[j])))<2**31,'mass')
        high=np.zeros(len(rows),dtype=np.int64)
        low=high.copy()
        nz=np.flatnonzero(q[j])
        for offset in range(0,len(nz),32):
            subset=nz[offset:offset+32]
            a=block[subset]
            m.check(-base*base<int(a.min())<=int(a.max())<base*base,'limbs')
            high+=q[j,subset].astype(np.int64)@(a>>27)
            low+=q[j,subset].astype(np.int64)@(a&(base-1))
        den=m.DEN<<int(p[j])
        amount=sum(h*abs(base*int(x)+int(y)-(den if k==j else 0))
                   for k,(h,x,y) in enumerate(zip(H,high,low,strict=True)))
        cost=Q(amount,den*H[j])
        cap=Q(sum(map(int,record[j,:2])),2**40)
        m.check(cost<=cap<1,('direct product',tag,j))
        print('PASS_UNROUNDED_PRODUCT',tag,j,len(nz),flush=True)

if __name__=='__main__':
    for tag in m.SPECS:
        if len(sys.argv)>1:
            full_products(Path(sys.argv[1])/tag,tag)
        else:
            from propose import propose
            with TemporaryDirectory() as tmp:
                d=Path(tmp)
                m.write(d,10,tag)
                full_controls(d,tag)
                propose(d)
                full_products(d,tag)
