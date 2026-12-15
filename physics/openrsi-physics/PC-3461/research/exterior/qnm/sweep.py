"""Targeted biaxial gravitational modes and non-collocation checks."""
import csv
import argparse
from panels import Multi, Piecewise, Grid, grid, Background, HERE, np, sys
sys.path.insert(0,str(HERE.parent/'qnm_alternate'))
import filter_mode as test

seeds = {
    'a':(0,5.28943-3.70539j),
    'b':(2,3.77244-2.03978j),
    'c':(2,5.86988-3.51951j),
    'd':(2,6.80154-4.07954j),
    'e':(2,7.32318-4.49854j),
    'f':(2,9.55749-3.97228j),
    'g':(4,9.58842-1.32287j),
    'h':(4,9.97936-3.05862j),
    'i':(2,8.10214-5.88298j),
    'j':(0,8.66515-7.63829j),
    'k':(1,2.01540-.10641j),
    'l':(1,5.31899-3.67921j),
    'm':(1,5.71793-4.63478j),
    'n':(1,7.65043-4.08222j),
    'o':(3,7.43965-1.68338j),
    'p':(3,8.26454-3.52269j),
    'q':(3,9.45440-3.09492j),
    'r':(3,11.58417-3.70912j),
    's':(5,11.64013-1.12414j),
    't':(5,11.82496-2.70635j),
}

def inspect(m,n=11):
    mu=np.polynomial.legendre.leggauss(19)[0]
    t=np.sin(np.pi*(np.arange(n)+.357)/(2*n))**2
    zs=[np.array([0.])]+[m.grid.segment(i,t) for i in range(len(m.c))]
    z=np.concatenate(zs)
    bg=test.unpack(m.bg.jet(z,mu,compact=False))
    H=test.unpack(m.jet(z,mu),-1j*m.omega)
    J=test.observer(np.linalg.inv(test.unpack(m.bg.jet(z.real,mu,compact=False))[0]))
    E,C,tr=test.lin_einstein(bg,H)
    def profile(x):
        return np.max(x.reshape(len(z),len(mu)),axis=1)
    size=profile(test.magnitude(J,H[0]))
    result={}
    for key,data in [('ein',test.magnitude(J,E)),('lorenz',test.magnitude(J,C)),('trace',abs(tr))]:
        a=profile(data)
        result[key]=np.max(a)/max(size)
        if key=='ein':
            result['horizon']=a[0]/size[0]
            result['outer']=max(a[1+2*n:])/max(size[1+2*n:])
    result.update(test.boundary_report(m,mu))
    result.update(orbit=test.orbit_signal(m),charge=max(test.charge_test(m)),
                  tail=max(np.max(abs(c[-2:])) for c in m.c))
    return {k:float(v) for k,v in result.items()}

def run(tau=.1,J=10,n=14,angle=1.45,degree=None,fix=0.,keys="abcdefghiklmnopqrst",save=None,scale=4.):
    bg=Background(tau,degree=degree,scale=scale)
    g=grid(n,angle)
    prev=None
    for key in keys:
        j,target=seeds[key]
        degrees=(j,) if tau==0 else tuple(range(j%2,J+1,2))
        if degrees!=prev:
            p=Multi(bg,g,degrees,trace_fix=fix)
            prev=degrees
        om,y=p.near(target,k=1)
        m=p.mode(om[0],y[:,0])
        row=dict(key=key,tau=tau,J=max(degrees),n=n,angle=angle,degree=degree,fix=fix,
                 scale=scale,clock=bg.clock,re=m.om.real,im=m.om.imag,**inspect(m))
        if save:
            np.savez_compressed(HERE/'modes'/(save+key+'.npz'),om=m.om,tau=tau,scale=scale,
                                degree=degree or 0,points=g.points,counts=g.counts,
                                degrees=degrees,values=m.values)
        yield row

def read(path):
    with np.load(path) as f:
        bg=Background(float(f['tau']),degree=int(f['degree']) or None,scale=float(f['scale']))
        return Piecewise(bg,Grid(f['points'],f['counts']),f['degrees'],complex(f['om']),f['values'])

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--tau',type=float,default=.1)
    a.add_argument('--J',type=int,default=10)
    a.add_argument('--n',type=int,default=14)
    a.add_argument('--degree',type=int)
    a.add_argument('--angle',type=float,default=1.45)
    a.add_argument('--fix',type=float,default=0.)
    a.add_argument('--keys',default='abcdefghiklmnopqrst')
    a.add_argument('--save')
    a.add_argument('--scale',type=float,default=4.)
    writer=None
    for r in run(**vars(a.parse_args())):
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator="\n")
            writer.writeheader()
        writer.writerow(r)
        sys.stdout.flush()
