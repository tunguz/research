from pivot import *
def make_strict(data,out,amount=.18):
    nodes,links,cuts,ablist=out
    P=QMap(data['E']);D=Map(float(data['E']));inv=Inverse(P)
    start=len(cuts)
    for j,(i0,i1) in enumerate(cuts):
        arc=data['arcs'][j][i0:i1+1];A,B=ablist[j];n=len(arc)
        mid=np.argmin([a['ratio'] for a in arc])
        for sign,corner in [(1,'plus'),(-1,'minus')]:
            delta=[];cost=[]
            for k in range(n-1):
                i=k+1;a=arc[k];b=arc[i];z=fl(a[corner])
                Q=nodes[start+i]
                u,s=nodes[start+k]['u'],nodes[start+k]['s']
                li=np.array([1.,-B[k]])@b['R'][0 if sign==1 else 1]
                lo=-A[i];hi=min(B[i],-li[1]/li[0]) if li[0]>0 else B[i]
                if hi<=lo:raise ValueError(('empty corner wedge',j,k,lo,hi))
                def curvature(v,index):
                    h=fl(v);L=np.linalg.norm(h)
                    e=2e-6*h/L
                    dd=((D(z+e,True)[1]-D(z-e,True)[1])@h)*(L/4e-6)
                    return float(coordinates(dd,Q['u'],Q['s'])[index])
                pa=sign*curvature(s,0);pb=-sign*curvature(u,1)
                # Only the adverse sign of a quadratic coefficient contributes at a monotone endpoint.
                # A small additional allocation keeps all border conditions strict.
                a0=max(pa,0)+.03*abs(pa)+.00001
                b0=max(pb,0)+.03*abs(pb)+.00001
                frac=.04+.92*a0/(a0+b0)
                tau=lo+(hi-lo)*frac
                delta.append(b['n']+tau*b['d'])
                cost.append((a0+b0)/(hi-lo))
            cost=np.array(cost)
            # Allocate independent deformation on the two sides of the shooting point.
            for sl in [slice(None,mid),slice(mid,None)]:
                arr=cost[sl];arr[:]=amount*(.47*arr/arr.sum()+.03/len(arr))
            corrected=[None]*n;corrected[mid]=arc[mid][corner]
            for k in range(mid,n-1):corrected[k+1]=P(corrected[k])-delta[k]*(sign*cost[k])
            for k in range(mid-1,-1,-1):corrected[k]=inv(corrected[k+1]+delta[k]*(sign*cost[k]))
            if sign==1:plus=corrected
            else:minus=corrected
        for i,(a,p,m) in enumerate(zip(arc,plus,minus)):
            c=(p+m)/2;d=(p-m)/2
            u,s=vectors(dict(d=d,n=a['n']),A[i],B[i]);nodes[start+i]=dict(c=c,u=u,s=s)
        start+=n
    return out

def get_design(energy,phase,mu,base,amount=.18,scale=1,pad=.004,iters=2,folder=''):
    key=f'trials/dia{energy}-{phase}'
    chpath=Path(key+(f'-mu{mu}' if mu else '')+'--1-ch.pkl')
    ppath=Path(folder) if folder else Path(key+f'-mu{mu}-r{base}-a{amount}-s{scale}-p{pad}-i{iters}.pkl')
    if chpath.exists():
        with chpath.open('rb') as f:data=pickle.load(f)
    else:
        with open(key+'.pkl','rb') as f:datum=pickle.load(f)
        data=chords(datum,-1,mu=mu)
        with chpath.open('wb') as f:pickle.dump(data,f)
    if ppath.exists():
        with ppath.open('rb') as f:return data,pickle.load(f)
    pre,err=fit_pivot(data,base,scale,pad,iters)
    if err:raise ValueError(err)
    make_strict(data,pre,amount)
    with ppath.open('wb') as f:pickle.dump(pre,f)
    return data,pre

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--mu',type=float,default=0);ap.add_argument('--base',type=float,required=True);ap.add_argument('--amount',type=float,default=.18);ap.add_argument('--scale',type=float,default=1);ap.add_argument('--pad',type=float,default=.004);ap.add_argument('--iter',type=int,default=2);ap.add_argument('--out',required=True)
    a=ap.parse_args();data,pre=get_design(a.energy,a.phase,a.mu,a.base,a.amount,a.scale,a.pad,a.iter,a.out)
    print('calculated',a.out,flush=True)
