"""Fit widths to numerical orbits and write rational covering certificates."""
import argparse
import json,pickle
from pathlib import Path
import numpy as np
from qmap import mp,fl,coordinates,cross, length

def coeff(a,b,back=False):
    # Compute projected derivatives before conversion to binary64.
    x='q' if back else 'p'; J=a['K' if back else 'J']; H=a['G' if back else 'H']
    u,s=b['u'],b['s']; det=cross(u,s)
    src=np.array([a['u'],a['s']]).T
    ad=fl(np.array([coordinates(J@v,u,s) for v in src.T]).T)
    delta=fl(coordinates(a[x]-b['c'],u,s))
    l=1 if back else 0
    dual=fl(np.array([-u[1],u[0]])/det if back else np.array([s[1],-s[0]])/det)
    V=fl(src)
    hess=V.T@np.tensordot(dual,H,axes=(0,0))@V
    hc=abs(np.array([.5*hess[0,0],.5*(hess[0,1]+hess[1,0]),.5*hess[1,1]]))
    return [abs(ad[l,l]),abs(ad[l,1-l]),abs(delta[l]),*hc]

def graph(data, depth, shifts=None, anchor=.5, self_edges=True):
    fixed=data['fixed'];arcs=data['arcs']
    n=len(fixed)
    nodes=list(fixed);edges=[];U0=np.zeros(n);S0=np.zeros(n);ends=[]
    for j,arc in enumerate(arcs):
        start=j;target=(j+1)%n;f,g=fixed[start],fixed[target]
        m=len(arc)
        if shifts is None:
            d=depth if np.ndim(depth)==0 else depth[j*2]
            e=depth if np.ndim(depth)==0 else depth[j*2+1]
            i0=next(i for i in range(m) if length(arc[i]['c']-f['c'])>=d)
            i1=next(i for i in reversed(range(m)) if length(arc[i]['c']-g['c'])>=e)
        else:
            i0,i1=shifts[2*j:2*j+2]
        first,last=len(nodes),len(nodes)+i1-i0
        if last<=first:raise ValueError('empty arc')
        nodes.extend(arc[i0:i1+1])
        edges.extend([(start,first)]+[(i,i+1) for i in range(first,last)]+[(last,target)])
        lam=abs(float(coordinates(f['J']@f['u'],f['u'],f['s'])[0]))
        U0[start]=abs(float(coordinates(arc[i0]['c']-f['c'],f['u'],f['s'])[0]))/lam**anchor
        S0[target]=abs(float(coordinates(arc[i1]['c']-g['c'],g['u'],g['s'])[1]))/lam**anchor
        ends.extend([i0,i1])
    if self_edges:edges.extend((i,i) for i in range(n))
    return nodes,edges,U0,S0,ends

def control(nodes,edges,U0,S0,margin=1.013,curve=1.1,lower=1e-31,iterations=160,extra=1e-13,cache=None):
    n=len(nodes);nf=len(U0);ne=len(edges)
    if cache is None:cache={}
    def coefficients(i,j):
        key=id(nodes[i]),id(nodes[j])
        if key not in cache:
            cache[key]=coeff(nodes[i],nodes[j]),coeff(nodes[j],nodes[i],True)
        return cache[key]
    F,B=np.array([coefficients(i,j) for i,j in edges]).transpose(1,0,2)
    si,ti=np.array(edges).T
    if (np.min(F[:,0])<1e-40 or np.min(B[:,0])<1e-40):return None
    # One positive inequality for every outbound side and its time reverse.
    # The additive term is in physical section units.
    sin=np.array([abs(float(cross(z['u'],z['s']))) for z in nodes])
    F[:,2]+=lower/sin[ti];B[:,2]+=lower/sin[si]
    U=np.full(n,1e-80);S=U.copy();U[:nf]=U0;S[:nf]=S0
    def required(A,sub,other,nextw,xx,yy):
        bend=A[:,3]*xx**2+A[:,4]*xx*yy+A[:,5]*yy**2
        return (margin*nextw+A[:,2]+A[:,1]*other+curve*bend)/A[:,0]
    for j in range(iterations):
        dU=required(F,U[si],S[si],U[ti],U[si],S[si])
        dS=required(B,S[ti],U[ti],S[si],U[ti],S[ti])
        U1=U.copy(); S1=S.copy()
        np.maximum.at(U1,si,dU);np.maximum.at(S1,ti,dS)
        rat=max(np.max(U1[:nf]/U0),np.max(S1[:nf]/S0))
        if rat>1.2 or max(U1.max(),S1.max())>2:return None
        U1[:nf]=U0;S1[:nf]=S0
        diff=max(np.max(U1/U),np.max(S1/S))
        U,S=U1,S1
        if diff<1+extra:break
    if rat>1.0000001 or diff>1+1e-7:return None
    return U,S,rat,j

def number(z):
    if z==0:return "0"
    return mp.nstr(z,62,min_fixed=-150,max_fixed=150,strip_zeros=True)[:79].rstrip("0").rstrip(".") if abs(z)<1 else mp.nstr(z,62,min_fixed=-150,max_fixed=150)
def save(path,data,nodes,edges,U,S,bits=118,order=22,deg=1,step='1/5',segments=1):
    names=['N'+str(i) for i in range(len(nodes))]
    doc={'E':data['E'],'integrator':dict(bits=bits,order=order,tm_degree=deg,step=step),'hsets':[],'coverings':[[names[i],names[j]] for i,j in edges]}
    for name,n,wu,ws in zip(names,nodes,U,S):
        doc['hsets'].append(dict(name=name,center=[number(z) for z in n['c']],u=[number(z*wu) for z in n['u']],s=[number(z*ws) for z in n['s']],segments=segments))
    path=Path(path);path.mkdir(exist_ok=True,parents=True)
    (path/'certificate.json').write_text(json.dumps(doc,indent=1)+'\n')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('energy');ap.add_argument('--geo');ap.add_argument('--out');ap.add_argument('--margin',type=float,default=1.013);ap.add_argument('--anchor',type=float,default=.5)
    ap.add_argument('--depth',type=float,nargs='+');ap.add_argument('--order',type=int,default=22);ap.add_argument('--bits',type=int,default=118);ap.add_argument('--step',default='1/5');ap.add_argument('--degree',type=int,default=1);ap.add_argument('--rounding',type=float,default=1e-32);ap.add_argument('--curve',type=float,default=1.1)
    args=ap.parse_args()
    with open(args.geo or f'trials/geo{args.energy}.pkl','rb') as f:data=pickle.load(f)
    cache={}; depths=args.depth or 10.**np.arange(-2.,-21,-.15)
    found=set()
    for dep in depths:
        z,e,u,s,ends=graph(data,dep,anchor=args.anchor)
        if tuple(ends) in found:continue
        found.add(tuple(ends))
        res=control(z,e,u,s,margin=args.margin,curve=args.curve,lower=args.rounding,cache=cache,iterations=500)
        if res is not None:
            U,S,k,it=res
            thickness=min(min(a,b)*abs(float(cross(n['u'],n['s']))) for a,b,n in zip(U,S,z))
            print('feasible',len(z),'depth',dep,'ends',ends,'thin',thickness,'max size',max(U.max(),S.max()),'iterations',it,flush=True)
            if args.out:save(args.out,data,z,e,U,S,args.bits,args.order,args.degree,args.step)
            break
    else:print('infeasible')
if __name__=='__main__':main()
