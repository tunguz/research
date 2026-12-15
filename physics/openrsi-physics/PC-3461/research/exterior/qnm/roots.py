from contour import *
sys.path.insert(0,str(HERE.parent/'qnm_alternate'))
from filter_mode import report


def search(j,n=32,maximum=10):
    p=Pencil(Background(0,scale=4),n,degrees=(j,))
    o,y=p.all()
    ok=np.flatnonzero((o.real>0.12)&(o.real<maximum)&(o.imag>-7)&(o.imag<4))
    best=[]
    for i in ok:
        m=p.mode(o[i],y[:,i])
        r=report(m,z=np.linspace(.03,.97,11))
        best.append((max(r[k] for k in ['trace','lorenz','ward','ein']),o[i],r))
    for err,f,r in sorted(best,key=lambda v:v[0])[:8]:
        print('%d %8.5f %8.5f L %.2g E %.2g W %.2g S %.2g'%(j,f.real,f.imag,
             r['lorenz'],r['ein'],r['ward'],r['stress']))


if __name__=='__main__':
    for j in (2,4,6,8):
        search(j)
