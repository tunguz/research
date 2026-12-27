"""Additional checks for stage1.md."""
if not __debug__:
    raise RuntimeError("run without -O")
from fractions import Fraction as F
import json,ast
from pathlib import Path
p=Path('review/rt-independent')
lines=Path('output/verification/inputs/rt/RefA.dat').read_text().splitlines()
tables=list(map(ast.literal_eval,lines[12::7]))
raw=json.loads((p/'exterior/certificate.json').read_bytes())
leaves=json.loads((p/'exterior/leaves.json').read_bytes())
mu=F(722873400,2**32); R=F(5,4)
def twice(m,n,s,j):
    a,u,v,w=(t[m][n][j] for t in tables)
    c,e,g=(x*(n%2) for x in [u,v,w])
    b,d,f=u-c,v-e,w-g
    if s:return [[2*(b-d),a-2*c],[-a-2*e,4*b-2*c-a],[2*(b+d),4*b-2*c-a]]
    return [[2*(b-d),a-2*c,-a+2*c,0], [2*a-4*e,8*b,-4*b,4*f],[0,-2*a-4*c,2*a,-4*g],[-2*a,0,0,0],[-4*b,0,0,0],[4*g,0,4*f,4*b],[4*f,0,-4*g,-4*c]]
def match(x,y):assert 0<=F(y)-x<F(1,10**15),(x,y)
for s,name in enumerate(['primary','sharp']):
    h=raw[name]; M,N=h['cut']; H=h['weights']
    norms=[[0]*len(H) for _ in h['families']]
    cap=0
    for m in range(41):
        for n in range(101):
            w=(1+(m>0))*(1+(n>0))*65**m*5**n<<(6*(40-m)+2*(100-n))
            for j in range(2):
                for i,row in enumerate(twice(m,n,s,j)):
                    for l,x in enumerate(row):
                        cap=max(cap,abs(x))
                        norms[i][l]+=w*abs(x)
    counts=boxes=0; far=[]; tail=[]; finite=[]
    for i,h0 in enumerate(h['families']):
        mp=int(i>=5); np=int(i%2==0); weight=H[(i+1)//2]
        ev={}; active=set(); count=0
        for l,r,p0,q,z in leaves[name][i]:
            assert 0<=l<=r<800 and 0<=p0<=q<2400 and p0%2==q%2==np and l%2==r%2==mp and (p0>122 or p0==q)
            ev.setdefault(l,[]).append((p0,q))
            ev.setdefault(r+2,[]).append((p0,q))
        for m in range(mp,800,2):
            for point in ev.get(m,[]):active.symmetric_difference_update({point})
            u=np+N*(m<M)
            for start,stop in sorted(active):
                assert start==u
                count+=(1+(m>0))*(1+(stop-u)//2)
                u=stop+2
            assert u==2400+np
        assert count==h0['finite_columns']
        assert count==sum((r-l+2-int(l==0))*(1+(q-p0)//2) for l,r,p0,q,_ in leaves[name][i])
        counts+=count; boxes+=len(leaves[name][i])
        a=b=0
        for l,mass in enumerate(norms[i]):
            t=F(mass,2**511)
            match(t,h0['norms'][l])
            gamma=({(0,1):1} if s else {(0,1):1,(0,2):-1,(2,1):2,(6,3):2}).get((i,l),0)
            g=2*mu*abs(gamma)/(1-R**-2)
            q=R**(-1 if l else -2)
            c=F(3*H[l],2*weight)*(1+q)/(1-q)
            a+=c*(t+g/R)/min(380,2278*mu)
            b+=c*g*R**-123/mu
        match(a,h0['far']);match(b,h0['tail'])
        z=F(max(v[-1]for v in leaves[name][i]),2**36)
        match(max(a,z)+b,h0['bound'])
        far.append(a);tail.append(b);finite.append(max(a,z)+b)
    print(name,counts,boxes,cap.bit_length(),[(x*10**15).__ceil__() for x in [max(far),max(tail),max(finite)]])
rec=json.loads((p/'residual/certificate.json').read_bytes())
assert len(set(x[0] for x in rec['primes']))==22
for q,g in rec['primes']:assert pow(g,2**31,q)==q-1 and q<2**62
print('crt cap margin',rec['crt']//(48*rec['mass']**2))
from functools import cache
twice=cache(twice)
def direct(s,i,m,p,alltail):
    name=['primary','sharp'][s]; H=raw[name]['weights']
    z=0
    K=p+100
    for l,h in enumerate(H):
        gamma=({(0,1):1} if s else {(0,1):1,(0,2):-1,(2,1):2,(6,3):2}).get((i,l),0)
        for a in range(-40,41):
            force=[]
            for k in range(K+1):
                x=y=0
                for n in ([p,-p] if p else [0]):
                    b=abs(k-n)
                    if b<=100:
                        x+=twice(abs(a),b,s,0)[i][l]
                        y+=twice(abs(a),b,s,1)[i][l]*(-1 if a<0 else 1)
                if gamma and a==0 and p>k and (p-k)%2 and (alltail or p-k<=121):
                    x+=gamma*(-1)**((p-k)//2)*(722873400<<40)
                force.append((x,y))
            if not any(x or y for x,y in force):continue
            den=1; mass=sx=sy=0
            for k in range(K,-1,-1):
                x,y=force[k]
                if l==0 and k%2==0:
                    assert x==0 and y==0
                    mass*=5
                    continue
                x=x*den-sx; y=y*den-sy
                d=722873400*(k+1);t=(m+a)<<31
                u=d*x+t*y; v=d*y-t*x
                scale=d*d+t*t
                sx=sx*scale+2*k*722873400*u
                sy=sy*scale+2*k*722873400*v
                den*=scale
                mass=(5*mass*scale)+((1+(k>0))*(abs(u)+abs(v))<<(2*(K-k)))
            wt=F(65,64)**(abs(m+a)-m)*R**-p*F(h,H[(i+1)//2]*(1+(p>0)))
            numerator=mass*wt.numerator<<61
            denominator=den*wt.denominator<<(2*K)
            z+=-(-numerator//denominator)
    return F(z,2**100)
for s,name in enumerate(['primary','sharp']):
    for i,h0 in enumerate(raw[name]['families']):
        m,_,p,_,z=h0['largest']
        assert z==max(b[4] for b in leaves[name][i])
        d=direct(s,i,m,p,False)
        full=direct(s,i,m,p,True) if d and p>121 and ((s==0 and i in (0,2,6)) or (s and i==0)) else d
        print(s,i,m,p,*[-(-t*10**9//1) for t in [d,full,F(z,2**36)]])
        assert d<=F(z,2**36) and full<=F(h0['bound'])

for s,i,m,p in [(0,1,0,174),(0,6,59,1),(0,2,58,123),(1,1,26,122),(1,2,798,79)]:
    name=['primary','sharp'][s]
    z,=[b[4] for b in leaves[name][i] if b[0]<=m<=b[1] and b[2]<=p<=b[3]]
    d=direct(s,i,m,p,False)
    full=direct(s,i,m,p,True) if p>121 and ((s==0 and i in (0,2,6)) or (s and i==0)) else d
    print(s,i,m,p,*[-(-t*10**9//1) for t in [d,full,F(z,2**36)]])
    assert d<=F(z,2**36) and full<=F(z,2**36)+F(raw[name]['families'][i]['tail'])
