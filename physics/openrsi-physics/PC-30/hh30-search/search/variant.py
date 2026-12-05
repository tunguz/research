"""Fit independent face orientations on each global arc before joining the saddle passages."""
import argparse,pickle,warnings
import numpy as np
from pathlib import Path
from scipy.optimize import OptimizeWarning
from pivot import *
from smart import make_strict
from passages import construct

def raw(data,pars,base=2e-8,pad=.004,iters=2):
    cuts,U,S=choose(data,base,.5)
    D=Map(float(data['E']))
    nodes=[dict(c=f['c'],u=u*f['u'],s=s*f['s']) for f,u,s in zip(data['fixed'],U,S)]
    AB=[];links=[]
    for j,(i0,i1) in enumerate(cuts):
        arc=data['arcs'][j][i0:i1+1];extra=None
        for it in range(iters+1):
            ab,err=pivot_bounds(arc,pars[j],pad,extra)
            if err:raise ValueError((j,it,err))
            if it<iters:extra=face_derivatives(arc,ab,D)
        A,B=ab;start=len(nodes)
        for a,aa,bb in zip(arc,A,B):
            u,s=vectors(a,aa,bb);nodes.append(dict(c=a['c'],u=u,s=s))
        last=len(nodes)-1
        links.extend([(j,start)]+[(i,i+1) for i in range(start,last)]+[(last,1-j)])
        AB.append(ab)
    links.extend((i,i) for i in [0,1])
    return (nodes,links,cuts,AB)

if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('data');p.add_argument('pre');p.add_argument('out');p.add_argument('--shapes',nargs=6,type=float,required=True);p.add_argument('--amount',type=float,default=.12);p.add_argument('--base',type=float,default=2.e-8);p.add_argument('--pad',type=float,default=.004);p.add_argument('--branch',type=int);p.add_argument('--limit',type=int,default=650)
    a=p.parse_args();d=pickle.load(open(a.data,'rb'))
    pre=raw(d,np.array(a.shapes).reshape(2,3),a.base,a.pad)
    make_strict(d,pre,a.amount);pickle.dump(pre,open(a.pre,'wb'))
    r=construct(d,pre,36,24,branch=a.branch,limit=a.limit,output=a.out)
    print('result',r[0] if r else None,flush=True)
