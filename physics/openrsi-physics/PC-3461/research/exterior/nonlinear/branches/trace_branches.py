"""Follow the roots at each sign and resolve the two turning points."""
import csv
from pathlib import Path
import numpy as np
from continuation import Arc,encode,decode,geometry,load_seed,project,turn
import hunt

HERE=Path(__file__).resolve().parent


def output(name,rows):
    with (HERE/name).open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k:(format(v,'.13g') if not isinstance(v,str) else v) for k,v in r.items()})


def row(arc,p,x,t):
    diagnostic=geometry(p,x,True)
    e=arc.residual(p,x)
    assert np.max(abs(e[:-2]))<2.e-7 and np.max(abs(e[-2:]))<1.e-9
    return dict(tau=arc.tau,radial=p.n,angular=p.m,tangent=t[-1],
                collocation=np.max(abs(e)),**diagnostic)


def follow(tau):
    arc=Arc(tau)
    D=hunt.DEPTH[tau]
    refs=[encode(arc.problem(D),r) for r in hunt.load(tau)]
    runs=[('entrance',load_seed(tau,22,6),1,.1),
          ('through_turn',refs[0],-1,.065),
          ('other_arm',refs[0],1,.08)]
    paths=[]
    folds=[]
    checks=[]
    for name,x0,heading,maxstep in runs:
        points=[]
        for i,(x,t,p,nit) in enumerate(arc.steps(x0,heading,maximum=maxstep,count=110)):
            record=row(arc,p,x,t)
            points.append((x,t,record))
            paths.append(dict(path=name,index=i,**record))
            if p.depth>7.55 or x[-3]>2.05: break
        print(tau,name,len(points),'points, last D',x[-1],flush=True)
        assert p.depth>7.55 or x[-3]>2.05
        if name=='other_arm':
            assert all(t[-1]>0 for _,t,_ in points)
            continue
        # Test the interpolated crossing of the reference depth with a
        # standalone solve there, without seeding it with the desired root.
        crossing=[(a,b) for a,b in zip(points,points[1:]) if a[0][-1]<D<=b[0][-1]]
        assert len(crossing)==1
        a,b=crossing[0][0][0],crossing[0][1][0]
        p=arc.problem(D)
        guess=a+(b-a)*((D-a[-1])/(b[-1]-a[-1]))
        root=encode(p,p.balance(decode(p,guess)))
        diffs=[np.max(abs(r-root)) for r in refs]
        index=np.argmin(diffs)
        print(tau,name,'at common depth',D,'root',index,'errors',diffs,flush=True)
        assert min(diffs)<2.e-6 and index==(1 if name=='entrance' else 2)
        checks.append(dict(tau=tau,path=name,depth=D,root=index,
                           **{f'difference_{k}':err for k,err in enumerate(diffs)}))
        if name=='entrance':
            assert all(t[-1]>0 for _,t,_ in points)
            continue
        i,=np.flatnonzero(np.diff(np.sign([t[-1] for _,t,_ in points])))
        x,t,_=min(points[i:i+2],key=lambda pos:abs(pos[1][-1]))
        old=arc
        for n,m in ((22,6),(32,8),(44,10),(52,12)):
            new=Arc(tau,n,m)
            if n!=arc.n:
                x,t=project(old,new,x,t)
            x,t,p,curv=turn(new,x,t)
            info=row(new,p,x,t)
            folds.append(dict(**info,curvature=curv))
            print('turn',tau,n,p.depth,info['b4'],info['rms'],flush=True)
            old=new
        assert abs(folds[-1]['depth']-folds[-2]['depth'])<1.e-4
        assert folds[-1]['ein']<2.e-4
    return paths,folds,checks


def main():
    tables=[follow(tau) for tau in (-6,4)]
    for i,name in enumerate(['paths.csv','folds.csv','crossings.csv']):
        output(name,tables[0][i]+tables[1][i])
    print('PASS  turning points and common-depth crossings')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
