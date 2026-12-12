from assess import *
from itertools import combinations
from collections import Counter

def network(pattern,base):
    def rays(m):
        return {i for i in range(15) if m>>i&1}
    sig=list(base); shared=set()
    adj=[rays(m) for m in base]
    triangles=[]
    for p in pattern:
        t=[]
        for m in p:
            if m in sig and len(rays(m))>=2:
                j=sig.index(m)
                if j<15:shared.add(j)
            else:
                j=len(sig);sig.append(m);adj.append(rays(m))
                for i in rays(m):adj[i].add(j)
            t.append(j)
        for i,j in combinations(t,2):
            adj[i].add(j);adj[j].add(i)
        triangles.append(t)
    return adj,sig,shared,triangles

def rows(pattern,base):
    adj,sig,sh,ts=network(pattern,base)
    N=range(len(adj))
    def var(i,j):
        if i==j:return -1
        if j in adj[i]:return -2
        a,b=sorted((i,j));return b*(b-1)//2+a
    def pos(i,j):
        return j not in adj[i] and ((i<15 and (j>=15 or i in sh or j in sh)) or (j<15 and i>=15))
    def diff(i,j):return i!=j and (i<15 or j<15 or sig[i]!=sig[j] or j in adj[i])
    out={}
    def add(terms,rhs,sign=1,strict=False):
        q=[]
        for i,j in terms:
            x=var(i,j)
            if x==-1:rhs-=1
            elif x>=0:q.append(x)
        if q or sign*rhs<int(strict):
            a=(tuple(sorted(q)),sign,sign*rhs)
            out[a]=max(out.get(a,0),int(strict))
    for i,j in combinations(N,2):
        add([(i,j)],1,1,diff(i,j))
        if pos(i,j):add([(i,j)],0,-1,True)
    for i,j,k in combinations(N,3):
        if j in adj[i] and k in adj[i] and k in adj[j]:
            for v in N:
                for s in (-1,1):add([(v,i),(v,j),(v,k)],1,s)
    for i in N:
        for j in adj[i]:
            for a in adj[i]-{j}:
                for b in adj[j]-{a,i}:
                    px=pos(a,j) or any(diff(a,k) for k in adj[i]&adj[j])
                    py=pos(b,i) or any(diff(b,k) for k in adj[i]&adj[j])
                    add([(a,b),(b,i)],1,1,px and diff(b,i))
                    add([(a,b),(a,j),(b,i)],1,-1,px and py)
    return sorted([(*t,w)for t,w in out.items()])
def strictfind(p,base):
    data=rows(p,base)
    R=[];C=[];V=[];b=[];w=[]
    for k,(t,s,h,j) in enumerate(data):
        b.append(h);w.append(-j)
        for i in t:
            R.append(i);C.append(k);V.append(-s)
    A=sp.coo_matrix((V,(R,C)),shape=(1+max(R),len(data))).tocsc()
    m,n=A.shape
    sol=linprog(np.ones(n),A_ub=sp.vstack((A,np.array([b,w]))).tocsc(),b_ub=[0]*(m+1)+[-1],method='highs', options={'threads':1})
    if not sol.success:return None
    f=[(int(i),Fraction(float(sol.x[i])).limit_denominator(50000))for i in np.where(sol.x>1e-8)[0]]
    scale=lcm(*(v.denominator for i,v in f))
    ans=[(i,int(scale*v))for i,v in f]
    lhs=Counter();rhs=0;strict=0
    for i,y in ans:
        t,s,h,w=data[i];rhs+=h*y;strict+=w*y
        for k in t:lhs[k]+=s*y
    assert min(lhs.values(),default=0)>=0 and rhs<=0 and strict>0
    return ans
if __name__=='__main__':
 for i,p in sorted(set(genfile(sys.argv[1:]))):
    if not find(p,diags[i]):
       ans=strictfind(p,diags[i])
       if ans:print(i,'strict',len(ans),flush=True)
       else:
          print(i,p,flush=True)
          a,s,sh,ts=network(p,diags[i])
          print(ts)
          print('sh',sh)
          print('adj',a)
