"""Independent controls on the positive proposals. Requires only Python's standard library."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import zip_longest
from math import comb, lcm
from pathlib import Path
from random import Random
import gzip
import json
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[2]
S = 2**104
U = 2**24
LEB = F('10.976')


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def packet(raw, name):
    return json.loads(gzip.decompress((raw/name).read_bytes()))


def data(path):
    return json.loads(path.read_bytes())


def dot(x, y):
    return sum(a*b for a,b in zip(x, y, strict=True))


def ref_speed(L):
    # Recover beta at z=-1, not at the time center used by the producer.
    # T'_r(-1)=(-1)^(r-1)*r^2 in the unshifted variable.
    dy=dt=0
    for i,row in enumerate(L):
        for r,v in enumerate(row):
            t=v*(-1)**(i+r)
            dy-=2*r*r*t
            dt-=i*t
    return F(1000*dt,dy)


def paths(g,i,k):
    if g < 0:
        return [f'stage4-late/{(8*(-1-g)+j)*151000000}/1/{i:04}.gz' for j in range(9)]
    # k=-1 indicates a whole group, otherwise k selects the left or right half.
    def tag(j):
        if k < 0:
            return str(j)
        t=8*k+j
        return str(t//2) if t%2==0 else str(t)+'_2'
    return [f'stage4-clock/{g}/{tag(j)}/{i:04}.gz' for j in range(9)]


def atlas_check(raw,work):
    records=data(work/'products/groups.json')
    # Construct the phase grid from increasing breakpoints.
    knots=[F(7,32)]
    for end,step in [(F(1,2),F(1,32)),(1,F(1,16)),(2,F(1,8)),(3,F(1,4)),
                     (8,F(1,2)),(10,1),(22,2)]:
        while knots[-1]<end:
            knots.append(knots[-1]+step)
        check(knots[-1]==end,'nonintegral interval')
    knots.reverse()
    check(len(records)==47 and len(knots)==48,'group count')
    total=[]
    count=0
    for g,a in enumerate(records):
        root=raw/'stage4-clock'/str(g)
        n,s=a['n'],a['split']
        lo,hi=knots[g+1],knots[g]
        check(a['g']==g and [lo,hi]==list(map(F,a['x'])) and
              8*a['fit']<=lo<hi<=8*(a['fit']+1) and
              a['bins']==(4 if lo>=2 else 8) and 0<s<=n,'group '+str(g))
        for j in range(17):
            name=str(j)+'_2' if j%2 else str(j//2)
            slabs=sorted(int(x.stem) for x in (root/name).glob('*.gz'))
            check(slabs==list(range(s if j%2 else 0,n)),('packet interval',g,name))
        for i in (0,n-1):
            m=1+int(i>=s)
            for j in range(8*m+1):
                tag=str(j//m) if j%m==0 else str(j)+'_2'
                body=gzip.decompress((root/tag/f'{i:04}.gz').read_bytes())
                actual=ref_speed(json.loads(body)[0])
                x=F(j,8*m)
                beta=((1-x)*a['speeds'][0]+x*a['speeds'][1])/U
                check(0<beta<4 and abs(actual-beta)<F(1,10**18),('axial jet',g,i,j))
                count+=1
                if i==n-1:
                    total.append([g,n,j,m,str(beta),sha256(body).hexdigest()])
    check(len(total)==575 and sha256(json.dumps(total,separators=(',',':')).encode()).hexdigest()
          =='4d71c76ea53d96f77d5fa8a06337fdfaed450af9358bd3194db142681c75b203',
          'independent trapping face identity')
    print('PASS',count,'axial speed controls,',len(total),'terminal packets',flush=True)
    return records


def coverage(work,records):
    ranges=work/'ranges'
    d=data(ranges/'steps.json')
    cells,idx=d['cells'],d['offsets']
    seen=set()
    for a in records:
        g=a['g']
        for b in range(-1,a['bins']):
            key=f'g{g}b{b}' if b>=0 else f'p{g}'
            seq=idx[key]
            check(len(seq)==1+(a['n'] if b>=0 else 240) and seq[0]==0,key)
            check((ranges/(key+'.bin')).stat().st_size==112*cells*seq[-1],'size '+key)
            for i in range(len(seq)-1):
                if b<0:
                    low,high=map(F,a['x'])
                    patch=-1-a['fit']
                    names=paths(patch,i,0)
                    l,h=low/8-a['fit'],high/8-a['fit']
                else:
                    half=i>=a['split']
                    side=int(2*b>=a['bins']) if half else -1
                    names=paths(g,i,side)
                    l,h=(F(x,a['bins']) for x in (b,b+1))
                    if half:
                        l,h=2*l-side,2*h-side
                check(0<=l<h<=1,(g,b,i,'seam'))
                seen.add((key,seq[i],seq[i+1]-seq[i],tuple(names),l,h))
    check(len(idx)==335 and len(seen)==46572,'strip cover')
    lines=(ranges/'plan').read_text().splitlines()
    for line in lines:
        row=line.split()
        n,s,k=map(int,row[:3])
        check(n==cells and len(row)==12+4*k and s>0 and not s&(s-1),'range plan')
        for j in range(k):
            a=12+j*4
            p,d,pos=map(int,row[a+1:a+4])
            seen.remove((row[a],pos,s,tuple(row[3:12]),F(p,d),F(p+1,d)))
    check(not seen and len(lines)==6727,'missing range job')
    print('PASS 335 output sizes, 6727 stencils and 46572 range assignments',flush=True)
    return cells,idx


# Cardinal polynomials via finite differences, not a Vandermonde inversion.
@lru_cache(None)
def newton(i):
    row=[F(1)]
    for r in range(i):
        row=[(b-r*a)/(r+1) for a,b in zip(row+[F(0)],[F(0)]+row,strict=True)]
    return row


@lru_cache(None)
def cardinal(j):
    # Weights for samples at 0,1,...,8 in the ordinary power basis.
    z=[F(0)]*9
    for i in range(j,9):
        for m,x in enumerate(newton(i)):
            z[m]+=(-1)**(i-j)*comb(i,j)*x
    return z


def pullback(row,start,slope):
    return [slope**k*sum(row[i]*comb(i,k)*start**(i-k) for i in range(k,len(row)))
            for k in range(len(row))]


def evaluate(row,x):
    a=F(0)
    for v in reversed(row):
        a=x*a+v
    return a


def bernstein(row):
    d=len(row)-1
    return [sum(row[j]*F(comb(i,j),comb(d,j)) for j in range(i+1)) for i in range(d+1)]


def common(rows):
    q=lcm(*(v.denominator for r in rows for v in r))
    return [[int(x*q) for x in r] for r in rows],q


def bisect(row):
    # One de Casteljau subdivision at 1/2, keeping a common integer denominator 2^d.
    left,right=[],[]
    d=len(row)-1
    for j in range(d+1):
        left.append(row[0]<<(d-j))
        right.append(row[-1]<<(d-j))
        row=[x+y for x,y in zip(row,row[1:])]
    return left,right[::-1]


def maximum(rows,depth):
    if not depth:
        return max(sum(map(abs,t)) for t in zip(*rows,strict=True))
    left,right=zip(*(bisect(x) for x in rows),strict=True)
    return max(maximum(left,depth-1),maximum(right,depth-1))


def alias_control(fees):
    # xi=2v-1 on the full phase interval, with sample coordinates v=j/8.
    # Use exact Bernstein ordinates of degree 8 first, then degree elevation.
    basis=[bernstein(pullback(cardinal(j),F(0),F(8))) for j in range(9)]
    A,d=common(basis)
    check(maximum(A,7)<LEB*(d<<56),'Lebesgue constant')
    check(len(fees)==57,'degree-65 term')
    for k,cap in enumerate(fees,9):
        den=4**k*d
        interp=[sum((j-4)**k*A[j][i] for j in range(9)) for i in range(9)]
        # Bernstein coefficients of (2v-1)^k are alternating signs.
        diff=[F((-1)**(k-i))-F(sum(comb(8,j)*comb(k-8,i-j)*interp[j]
                   for j in range(max(0,i-k+8),min(8,i)+1)),den*comb(k,i)) for i in range(k+1)]
        r,q=common([diff])
        bound=F(maximum(r,6),q<<(k*6))
        check(bound<=cap<F('.588') and cap-bound<F(1,2**72),('alias fee',k))
    print('PASS independent Lebesgue and all 57 Bernstein alias bounds',flush=True)


# A small bivariate power-basis oracle for all seven residuals.
class Power(dict):
    def add(self,j,k,v):
        if v:
            self[j,k]=self.get((j,k),0)+v

    def __add__(self,b):
        a=Power(self)
        for (j,k),v in b.items():
            a.add(j,k,v)
        return a

    def __sub__(self,b):
        return self+(-1)*b

    def __rmul__(self,c):
        return Power((k,v*c) for k,v in self.items() if v)

    def __mul__(self,b):
        a=Power()
        for (i,j),u in self.items():
            if u:
                for (k,l),v in b.items():
                    a.add(i+k,j+l,u*v)
        return a

    def dy(self):
        return Power(((i,j-1),j*v) for (i,j),v in self.items() if j)

    def dz(self):
        return Power(((i-1,j),i*v) for (i,j),v in self.items() if i)

    def axis(self):
        return Power((k,v) for k,v in self.items() if k[1]==0)

    def by_y(self):
        check(not any(self.axis().values()),'polynomial divisibility')
        return Power(((i,j-1),v) for (i,j),v in self.items() if j)

    def mass(self):
        # y^k=(1+cos(theta))^k/2^k via half angles.
        total=defaultdict(F)
        for (i,k),v in self.items():
            if v:
                for j in range(k+1):
                    total[i,j]+=v*F((2 if j else 1)*comb(2*k,k+j),4**k)
        return sum(map(abs,total.values()))


one=Power({(0,0):1})
Y=Power({(0,1):1})
X=2*Y-one


def decode(a):
    out=Power()
    for i,row in enumerate(a):
        first,second=one,X
        mono=Power({(i,0):F(1,S)})
        for v in row:
            out+=v*(mono*first)
            first,second=second,2*X*second-first
    return out


def reference(node,beta):
    L,M,W,K,N,G,D=map(decode,node)
    R=Y*K
    H=2*R*L*G*N*N
    C=L.axis()
    Q=R*R
    p=(Q*N).dy().by_y()-K*W
    q=(Q*D).dy().by_y()-K*H
    dl=1000*L.dz()+beta*((Y-one)*L.dy()+C*L*D)
    dm=1000*M.dz()+beta*((Y-one)*M.dy()+M-C*L*N*(H-3*L*D))
    return [(R.dy()-L).mass(),(W*L-M).mass(),p.mass()/2,
            (G.axis()-one).mass()+(G.dy()-H).mass(),q.mass()/2,dl.mass(),dm.mass()]


def synthetic(work):
    rng=Random(20261218)
    tests=[]
    # Negative multipliers, almost cancelling terms, very small and mixed signed products.
    for z in (-2,-1,0,1,2):
        tests.append([[[S]],[[z*S]],[[z*S]],[[S]],[[z*S//2]],[[S]],[[z*S//4]]])
    for depth in (0,44,80,103,104):
        for _ in range(4):
            tests.append([[[rng.randint(-3,3)<<depth for _ in range(1+rng.randrange(3))]
                           for _ in range(1+rng.randrange(3))] for _ in range(7)])
    betas=[F(1),F(3,2),F(1_073_741_823,2**28),F(1,2**28),F(15_018_791,U)]
    chunks=[]
    for j,packet_ in enumerate(tests):
        b=betas[j%len(betas)]
        body=json.dumps(packet_).encode()
        chunks.append(f'{len(body)} {b.numerator} {b.denominator}\n'.encode()+body)
    out=subprocess.run([work/'products/nodes'],input=b''.join(chunks),capture_output=True,check=True)
    for j,(s,p) in enumerate(zip(out.stdout.splitlines(),tests,strict=True)):
        b=betas[j%len(betas)]
        power,*cost=map(int,s.split())
        check(power==145,'nodal scale')
        for f,(ref,c) in enumerate(zip(reference(p,b),cost,strict=True)):
            quote=F(c,(1<<power)*(b.denominator if f>=5 else 1))
            check(0<=quote-ref<F(1,2**92),('nodal charge',j,f,ref,quote))
    print('PASS',len(tests),'signed power-basis node controls on all seven rows',flush=True)


def probes(records):
    # Prefix, incoming clock, both halves of the first split, ordinary successors and terminal.
    for g,i in [(0,0),(2,189),(5,190),(7,239),(8,0),(22,44),(46,239)]:
        a=records[g]
        lo,hi=map(F,a['x'])
        yield f'p{g}',i,paths(-1-a['fit'],i,-1),lo-8*a['fit'],hi-8*a['fit']
    for g,b,t in [(0,0,0),(0,3,-1),(2,1,'pre'),(2,1,'split'),(2,2,'split'),
                  (2,3,-1),(8,1,1),(21,0,-5),(22,7,-1),(36,3,-1),(36,4,-1),
                  (46,0,'split'),(46,6,-4),(46,7,-1)]:
        a=records[g]
        if t in ('pre','split'):
            i=a['split']-int(t=='pre')
        else:
            i=t%a['n']
        d=a['bins']
        part=-1
        if i>=a['split']:
            d//=2
            part=b//d
        yield f'g{g}b{b}',i,paths(g,i,part),F(8*(b%d),d),F(8*(b%d+1),d)


@lru_cache(None)
def basis(x,m):
    # Integer weights for the raw T_j(2x-1), all with denominator b^(m-1).
    a,b=(2*x-1).as_integer_ratio()
    p=[1,a]
    while len(p)<m:
        p.append(2*a*p[-1]-b*b*p[-2])
    return [v*b**(m-j-1) for j,v in enumerate(p[:m])], b**(m-1)


def direct(field,x,z):
    n=len(field)
    y,q=basis(x,max(map(len,field)))
    u,v=z.as_integer_ratio()
    val=0
    for i,row in enumerate(reversed(field)):
        val=val*u+dot(row,y[:len(row)])*v**i
    return val,q*v**(n-1)


@lru_cache(None)
def derivative_basis(x,m):
    # d/dy T_j(2y-1)=2j U_{j-1}(2y-1).
    a,b=(2*x-1).as_integer_ratio()
    p=[0,1]
    while len(p)<m:
        p.append(2*a*p[-1]-b*b*p[-2])
    return [2*j*v*b**(m-j-1) for j,v in enumerate(p[:m])],b**(m-2)


def raw_oracle(p,beta,x,z):
    def jet(poly):
        m=max(2,max(map(len,poly)))
        t,den=basis(x,m)
        d,div=derivative_basis(x,m)
        a,b=z.as_integer_ratio()
        h=k=j=o=0
        for r,row in enumerate(poly):
            v=dot(row,t[:len(row)])
            w=a**r*b**(len(poly)-1-r)
            h+=v*w
            k+=dot(row,d[:len(row)])*w
            if r:
                j+=v*r*a**(r-1)*b**(len(poly)-r)
            o+=(sum(row[::2])-sum(row[1::2]))*w
        s=S*b**(len(poly)-1)
        return F(h,den*s),F(k,div*s),F(j,den*s),F(o,s)
    (l,m,w,k,n,g,d),der,t,axis=zip(*(jet(a) for a in p),strict=True)
    r=k+x*der[3]
    h=2*x*k*l*g*n*n
    c=axis[0]
    return [abs(r-l),abs(l*w-m),abs(k*(2*r*n+k*x*der[4]-w))/2,
            abs(axis[5]-1)+abs(der[5]-h),abs(k*(2*r*d+k*x*der[6]-h))/2,
            abs(1000*t[0]+beta*((x-1)*der[0]+c*l*d)),
            abs(1000*t[1]+beta*((x-1)*der[1]+m-c*l*n*(h-3*l*d)))]


def field_control(raw,work,cells,idx,records):
    n=0
    for key,i,names,left,right in probes(records):
        chart=[packet(raw,name) for name in names]
        base,stop=idx[key][i:i+2]
        count=stop-base
        matrix,den=common(list(zip(*(bernstein(pullback(cardinal(j),left,right-left))
                                    for j in range(9)),strict=True)))
        with (work/'ranges'/(key+'.bin')).open('rb') as stream:
            for field,samples in enumerate(zip(*chart,strict=True)):
                t=max(map(len,samples))
                r=max(len(row) for f in samples for row in f)
                flat=[[f[a][b] if a<len(f) and b<len(f[a]) else 0
                      for a in range(t) for b in range(r)] for f in samples]
                cols=list(zip(*flat,strict=True))
                # Linear interpolation losses against the exact restricted coefficient masses.
                w=[3*cells**2*a*(a-1)+count**2*b*b*(b*b-1)
                   for a in range(t) for b in range(r)]
                fee=[F(sum(v*abs(dot(row,c)) for v,c in zip(w,cols,strict=True) if v),
                       den*S*6*cells**2*count**2) for row in matrix]
                for sub,cell in [(0,0),(count//2,cells//3),(count-1,cells-1)]:
                    stream.seek(16*((cells*(base+sub)+cell)*7+field))
                    l,h=map(F,struct.unpack('<dd',stream.read(16)))
                    for a,b in [(0,0),(0,1),(1,0),(1,1),(F(1,3),F(2,5))]:
                        x=F(cell+b,cells)
                        z=F(2*(sub+a),count)-1
                        samples_at=[F(*direct(f,x,z)) for f in samples]
                        controls=[dot(row,samples_at)/(den*S) for row in matrix]
                        if a in (0,1):
                            for v,p in zip(controls,fee,strict=True):
                                check(l<=v-p<=v+p<=h,('exact Bernstein range',key,i,field,sub,cell))
                        else:
                            u=F(4,7)
                            test=left+u*(right-left)
                            nodal=dot([evaluate(cardinal(j),test) for j in range(9)],samples_at)/S
                            q=dot(controls,[comb(8,j)*(1-u)**(8-j)*u**j for j in range(9)])
                            check(l<=nodal==q<=h,('interior range',key,i,field))
                    n+=1
    print('PASS',n,'closed field cells with exact Bernstein curvature and interior probes',flush=True)


def adv(v,f):
    # Act by (x-1)∂_x+f, with x=2y-1. Differentiate and multiply by x separately.
    d=[0]*len(v)
    for i,a in enumerate(v):
        if a:
            for j in range(i-1,-1,-2):
                d[j]+=(2 if j else 1)*i*a
    p=[f*a-b for a,b in zip(v,d,strict=True)]
    for j,r in enumerate(d[:-1]):
        if j==0:
            p[j+1]+=r
        else:
            check(r%2==0,'odd derivative')
            p[j-1]+=r//2
            p[j+1]+=r//2
    return sum(map(abs,p))


def high_terms(packets,v,fees):
    # xi -> 4+4*xi is the ordinal of the phase node. Work over one lattice.
    weights,d=common(list(zip(*(pullback(cardinal(j),F(4),F(4)) for j in range(9)),strict=True)))
    d*=S
    mass=[[0]*9 for _ in range(8)]
    ad=[0,0]
    for f,items in enumerate(zip(*packets,strict=True)):
        for group in zip_longest(*items,fillvalue=()):
            cols=list(zip_longest(*group,fillvalue=0))
            for k,w in enumerate(weights):
                a=[dot(w,col) for col in cols]
                mass[f][k]+=sum(map(abs,a))
                if f==0:
                    mass[7][k]+=abs(sum((-1)**j*x for j,x in enumerate(a)))
                if k==8 and f<2:
                    ad[f]+=adv(a,f)
    c,b=(v[0]+v[-1])/2,abs(v[0]-v[-1])/2

    def component(word,dynamic=False):
        # Compute coefficients of a scalar product by ordered word extension.
        p=[1]
        for x in word:
            row=mass['LMWKNGDC'.index(x)]
            q=[0]*(len(p)+8)
            for j,z in enumerate(row):
                for k,t in enumerate(p):
                    q[j+k]+=z*t
            p=q
        w=dot(p[9:],fees[:len(p)-9])
        if dynamic:
            w=c*w+b*dot(p[8:],fees[:len(p)-8])
        return w/d**len(word)

    return [F(0),component('LW'),component('KKN')+component('KW')/2,
            component('KLNNG'),component('KKD')+2*component('KKLGNN')/3,
            component('CLD',True)+b*fees[0]*ad[0]/d,
            2*component('CKLLNNNG',True)+3*component('CLLND',True)+b*fees[0]*ad[1]/d]


def face(a,z):
    return [[sum(x*z**j for j,x in enumerate(row)) for row in zip_longest(*p,fillvalue=0)]
            for p in a[:2]]


def transfer(raw,records,g,i,k):
    if g<0 and not i:
        return [[[S],data(raw/f'stage4-late/{(8*(-1-g)+j)*151000000}/cut.json')[1]]
                for j in range(9)]
    if not i:
        lo,hi=map(F,records[g]['x'])
        fit=records[g]['fit']
        previous=paths(-1-fit,239,-1)
        at=[lo-8*fit+(hi-lo)*j/8 for j in range(9)]
    elif g>=0 and i==records[g]['split']:
        previous=paths(g,i-1,-1)
        at=[F(j,2)+k*4 for j in range(9)]
    else:
        return [face(packet(raw,p),1) for p in paths(g,i-1,k)]
    rows=[face(packet(raw,p),1) for p in previous]
    out=[]
    for t in at:
        w=[evaluate(cardinal(j),t) for j in range(9)]
        out.append([[dot(w,col) for col in zip_longest(*f,fillvalue=0)]
                    for f in zip(*rows,strict=True)])
    return out


def all_nodes(nodes,rows,records):
    check(len(nodes)==59647,'positive node count')
    counted=set()
    for (g,i,k),paid in rows.items():
        if g<0:
            check(-3<=g<0 and 0<=i<240 and k==0,'prefix chart ID')
            side=-1
            vt=[F(1)]*9
        else:
            group=records[g]
            parts=1+int(i>=group['split'])
            check(0<=i<group['n'] and 0<=k<parts,'suffix chart ID')
            side=k if parts==2 else -1
            a,b=group['speeds']
            vt=[F(a*(8*parts-r)+b*r,8*parts*U) for r in range(8*k,8*k+9)]
        check(len(paid)==9 and min(paid)>=0,'phase row')
        price=[v*(min(vt) if f>=5 else 1)/LEB for f,v in enumerate(paid[:7])]
        for path,beta in zip(paths(g,i,side),vt,strict=True):
            counted.add(path)
            v,items=nodes[path]
            check(v==beta and len(items)==7,'nodal speed and row count')
            for f,x in enumerate(items):
                p=price[f]
                check(0<=x*p.denominator<=p.numerator*(v.denominator if f>=5 else 1)*2**145,
                      ('nodal coverage',path,f))
    check(counted==nodes.keys(),'raw nodes outside the cover')
    print('PASS 59647 speeds and 423801 nodal charge comparisons',flush=True)


def audit_prices(raw,work,records,report,fees):
    rows={(g,i,k):list(map(F,z)) for g,i,k,z in report['charts']}
    check(len(rows)==len(report['charts']),'duplicate price')
    full=not report['partial']
    if full:
        check(len(rows)==6727,'price count')

    def selected():
        for k in range(-3,0):
            for i in (0,239):
                yield k,i,-1
        for a in records:
            g=a['g']
            yield g,0,-1
            if a['split']<a['n']:
                yield g,a['split']-1,-1
                for k in (0,1):
                    yield g,a['split'],k
                    yield g,a['n']-1,k
            else:
                yield g,a['n']-1,-1

    choose=[(g,i,k) for g,i,k in selected() if (g,i,max(0,k)) in rows]
    if full:
        check(choose==list(selected()),'missing selected chart')
    check((2,records[2]['split'],1) in choose,'pilot needs both halves of group 2')
    need={name for g,i,k in choose for name in paths(g,i,k)}
    stream=work/'products/nodes.jsonl'
    if not full and not stream.is_file():
        stream=work/'products/nodes.partial'
    costs={}
    schedule={}
    with stream.open() as source:
        for line in source:
            if not line.endswith('\n') and not full:
                break
            name,sha,speed,units=json.loads(line)
            if full:
                check(name not in schedule,'duplicate node')
                schedule[name]=(F(speed),units)
            if name in need:
                check(name not in costs,'duplicate charge')
                costs[name]=(sha,F(speed),units)
    check(costs.keys()==need,'missing nodal controls')
    if full:
        all_nodes(schedule,rows,records)
    for g,i,k in choose:
        packets=[]
        rates=[]
        controls=[]
        pre=transfer(raw,records,g,i,k)
        for j,name in enumerate(paths(g,i,k)):
            body=gzip.decompress((raw/name).read_bytes())
            check(sha256(body).hexdigest()==costs[name][0],name)
            packets.append(json.loads(body))
            if g<0:
                b=F(1)
            else:
                start,last=records[g]['speeds']
                t=F(j,8) if k<0 else F(j+8*k,16)
                b=((1-t)*start+t*last)/U
            check(costs[name][1]==b and 0<b<4,'clock speed')
            rates.append(b)
            control=[F(z,2**145*(b.denominator if f>=5 else 1))
                     for f,z in enumerate(costs[name][2])]
            for x,z in [(F(0),F(-1)),(F(2,5),F(-3,7)),(F(1),F(1))]:
                actual=raw_oracle(packets[-1],b,x,z)
                check(all(a<=b for a,b in zip(actual,control,strict=True)),
                      ('raw residual',name,x,z))
            for l,r in zip(face(packets[-1],-1),pre[j],strict=True):
                control.append(sum(abs(x-y) for x,y in zip_longest(l,r,fillvalue=0))/F(S))
            controls.append(control)
        alias=high_terms(packets,rates,fees)+[F(0),F(0)]
        actual=rows[g,i,max(k,0)]
        for f,v in enumerate(zip(*controls,strict=True)):
            value=(LEB*max(v)+alias[f])/(min(rates) if f in (5,6) else 1)
            check(0<=actual[f]-value<F(1,10**80),('phase charge',g,i,k,f))
    print('PASS',len(choose),'charts, all nine phase charges including restart and split jumps')
    print('PASS',len(choose)*9*3,'exact rational raw probes on all seven residual rows')


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--raw',type=Path,default=ROOT/'tmp')
    p.add_argument('--work',type=Path,default=ROOT/'tmp/positive-reconstruction')
    p.add_argument('--pilot',action='store_true',help='Check only an explicitly requested partial price run')
    p.add_argument('--prices',type=Path,help='Use these price rows with the same raw and range directory')
    args=p.parse_args()
    work,raw=args.work.resolve(),args.raw.resolve()
    report=data(args.prices or work/('pilot.json' if args.pilot else 'prices.json'))
    check(report['partial'] is args.pilot,'unexpected partial status')
    if args.pilot:
        print('Pilot price coverage only')
    records=atlas_check(raw,work)
    grid=coverage(work,records)
    fees=list(map(F,report['fees']))
    alias_control(fees)
    synthetic(work)
    field_control(raw,work,*grid,records)
    audit_prices(raw,work,records,report,fees)


if __name__=='__main__':
    main()

