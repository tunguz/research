"""Small-amplitude signed quotient on the whole terminal clock bracket."""
import argparse
from bisect import bisect_left,bisect_right
from itertools import zip_longest
import profiles as p
from profiles import R,ctx,ch,check,read,HERE,PRIOR,upper,bounds,sha256,json


def pm(s):
    return R(0,R(s).upper())


def high(raw,index,z,degree):
    vals=[R(0)]*273
    line=[(-1,16,-30,16,-1),(-2,4,0,-4,2),(1,-4,6,-4,1)][degree-2]
    for row in reversed(list(zip(*(x[index] for x in raw),strict=True))):
        vals=[x*z for x in vals]
        for j,r in enumerate(zip_longest(*row,fillvalue=0)):
            vals[j]+=sum(a*b for a,b in zip(line,r,strict=True))
    return [x/(24*2**(164-degree*27)) for x in vals]


def jets(n,tau):
    profile=read(PRIOR/'certificate.json',p.HASH['trial'])
    header=read(PRIOR/'chart.json',profile['sha256']['chart.json'])
    hashes={}
    raw=ch.read_slab(ch.SLABS,128,hashes)
    check(all(header['input_sha256'][k]==v for k,v in hashes.items()),'trials')
    z=500*tau-257
    check(abs(z)<1,'terminal time')
    h=R('1e-19')
    errors=[R(profile['terms'][w]['sup_error_up']) for w in ('V','U','V_eta','U_eta')]
    rows=[]
    for i in range(2):
        base=ch.extract(raw,i,z,False)
        a=ch.extract(raw,i,z,True)
        H=[high(raw,i,z,k) for k in (2,3,4)]
        slope=ch.diff(base)
        double=ch.diff(slope)
        d3=ch.norm1(ch.diff(double))+R('1e16')
        fees=(errors[i]/2**14,errors[i+2]/2**14,
              2*errors[i+2]/(h*2**14)+h*d3/2,errors[i]+R('7.4e-14'),
              errors[i+2]+R(['.00006','.012'][i]),
              R('4e-14')*(ch.norm1(H[1])+R('4e-14')*ch.norm1(H[2])))
        check(fees[2]<R('.001'),'spatial Taylor cost')
        for coeff,fee in zip((base,slope,double,a,ch.diff(a),H[0]),fees,strict=True):
            grid,chord=p.angles(ch.Band(coeff),n)
            rows.append((grid[::-1],chord+pm(fee)))
    return rows


class Prefix:
    def __init__(self):
        self.a={}
    def step(self,q):
        self.q=q
    def mean(self,key,field,j=0):
        h=self.q**(1+j)
        if key not in self.a:
            self.a[key]=field/(1+j)
            return self.a[key]
        left=self.a[key]
        right=h*left+(1-h)*(field/(1+j))
        self.a[key]=right
        return left.union(right)


def variations(y,lo,hi,fields,acc):
    l,ly,lyy,a,ay,h,m,my,myy,b,by,p2=fields
    acc.step(lo/hi)
    mean=acc.mean
    c,ca,ct=acc.axis
    k=mean('k',l)
    r=y*k
    n=mean('n',k*m/l,1)/k**2
    g=(2*y*y*mean('g',k*l*n*n,1)).exp()
    j=2*mean('j',k*k*l*g*n*n,2)/k**3
    d=r*j
    F=2*r*g*n**3-3*d*n
    dy=2*l*(g*n*n-j)
    Fy=l*(m/l**2-2*n)*(6*g*n*n-3*j)+n*l*(2*g*n*n+4*r*r*g*n**4-6*(g*n*n-j))
    v=1-y
    lt=v*ly-c*l*d
    mt=v*my-m+c*l*l*F
    lty=v*lyy-ly-c*(l*dy+ly*d)
    mty=v*myy-2*my+c*l*(l*Fy+2*ly*F)
    def vary(tag,u,uy,w,wy,C):
        K=mean(tag+'K',u)
        N=mean(tag+'N',(K*m+k*w-k*m*u/l)/l,1)/k**2-2*K*n/k
        G=2*y*y*g*mean(tag+'G',(K*l+k*u)*n*n+2*k*l*n*N,1)
        J=(2*mean(tag+'J',(2*K*k*l+k*k*u)*g*n*n+k*k*l*(G*n*n+2*g*n*N),2)/k**3-
           3*K*j/k)
        D=y*(K*j+k*J)
        f=2*y*((K*g+k*G)*n**3+3*k*g*n*n*N)-3*(D*n+d*N)
        return (v*uy-((C*l+c*u)*d+c*l*D),
                v*wy-w+(C*l*l+2*c*l*u)*F+c*l*l*f,K)
    ltt,mtt,kt=vary('t',lt,lty,mt,mty,ct)
    at,bt,ak=vary('a',a,ay,b,by,ca)
    return (l,a,h,lt,at,ltt),(m,b,p2,mt,bt,mtt),(
        k,ak,mean('k2',h),kt,mean('akt',at),mean('ktt',ltt)),ly,my,lyy,myy


def radial(n,tau):
    rows=jets(n,tau)
    grid=[(1-(R(i)/n).cos_pi())/2 for i in range(n+1)]
    grid[0]=R(0)
    grid[-1]=R(1)
    caps=[R(0)]*12
    acc=Prefix()
    acc.axis=tuple(rows[j][0][0]+rows[j][1] for j in (0,3,1))
    states=[]
    mins=R(100)
    derivatives=[R(0)]*8
    for i,(a,b) in enumerate(zip(grid,grid[1:])):
        check(a<b,'order')
        f=[p.cell(row,i) for row in rows]
        y=a.union(b)
        s=variations(y,a,b,f,acc)
        states.append(s)
        (l,u,_,lt,ut,ltt),(m,_,_,mt,vt,mtt),_,ly,my,_,_=s
        mins=min(mins,l.lower())
        limits=(ly,my,lt/l,mt,ut/l-u*lt/l**2,vt,ltt/l-(lt/l)**2,mtt)
        derivatives=[max(a,z.abs_upper()) for a,z in zip(derivatives,limits,strict=True)]
        caps=[max(old,z.abs_upper()) for old,z in zip(caps,s[0]+s[1],strict=True)]
    check(mins>R('.20'),'density')
    return grid,states,[acc.a[k] for k in ('k','aK','k2','tK','akt','ktt')],caps+[1/mins]+derivatives


def combine(row,t,lamb):
    x,a,h,d,v,u=row
    r=a+lamb*d
    s=h+lamb*v+lamb*lamb*u/2
    f=r+t*s
    return x,r,s,f,x+t*f


def evaluate(n,grid,states,edge,caps):
    t=pm('3.63e-14')
    E,A,H,Et,_,_=edge
    speed=1-Et/E
    check(speed>3,'clock')
    lamb=((A+t*H)/(E+t*(A+t*H))+pm('4e-13'))/speed
    check(abs(lamb)<1,'bracket')
    e,e1,e2,de,eh=combine(edge,t,lamb)
    mu=R('100.15346556405215').union(R('100.15346556405224'))
    keys=p.knots()
    w=p.poly(read(ch.MODE,p.HASH['mode']))
    q=p.poly(read(p.D/'bondi_stage4_quadratic_profile.json',p.HASH['quadratic']))
    wr,qr=(p.angles(ch.Band(v),n) for v in (ch.diff(w),q))
    starts,ends=[a.lower() for a in grid],[a.upper() for a in grid]
    peak=move=R(0)
    for i,(L,M,K,ly,my,lyy,myy) in enumerate(states):
        y=grid[i].union(grid[i+1])
        l,l1,l2,dl,lh=combine(L,t,lamb)
        m,m1,m2,dm,mh=combine(M,t,lamb)
        k,k1,k2,dk,kh=combine(K,t,lamb)
        x=y*k/e
        x1=(y*k1-x*e1)/e
        x2=(y*k2-x*e2-x1*de)/eh
        dx=x1+t*x2
        z=e*m/l**2
        z1=(e*m1+m*e1-2*z*l*l1)/l**2
        r=2*l*l2+dl*dl
        z2=(e*m2+m*e2+de*dm-z*r-z1*(2*l*l1+t*r))/lh**2
        f1=-e**2/l**3*(my-2*m*ly/l)
        f2=-e**3/l**4*(myy-5*my*ly/l+8*m*ly**2/l**2-2*m*lyy/l)
        f0=((Et*m+e*M[3])/l**2-2*z*L[3]/l+f1*(y*K[3]-x*Et)/e)/speed
        radius=(x+t*dx+pm('1e-17')).intersection(R('.5 +/- .5'))
        j=max(0,bisect_left(ends,radius.lower())-1)
        h=min(n,bisect_right(starts,radius.upper()))
        check(h>j,'image inclusion')
        def cover(row):
            a=p.cell(row,n-h)
            for b in range(n-h+1,n-j):
                a=a.union(p.cell(row,b))
            return a
        W=cover(wr)+pm('.000012')
        Q=cover(qr)
        df=f2+1210000*t*dx
        result=(z2+f1*x2+df*dx*dx/2+mu*W*dx+mu**2*Q+
                f0*(e2/e-(de/eh)**2/2))
        move=max(move,abs(dx).upper())
        cost=(abs(result)/p.weight(radius,keys)).upper()
        if cost>peak:
            peak=cost
            where=i
    return dict(price=upper(peak,18),move=upper(move,18),where=where,lambda_interval=bounds(lamb,18),
                E=bounds(E,18),clock=bounds(speed,18),peaks=[upper(c,16) for c in caps])


def run(n):
    with ctx.workprec(144):
        prior=json.loads((HERE/'profiles.json').read_bytes())
        a,b=map(R,prior['time'])
        grid,states,edge,caps=radial(n,a.union(b)+pm('1e-13'))
        return dict(grid=n,profiles=sha256((HERE/'profiles.json').read_bytes()).hexdigest(),**evaluate(n,grid,states,edge,caps))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--grid',type=int,default=65536)
    opts=parser.parse_args()
    record=run(opts.grid)
    raw=json.dumps(record,indent=2)+'\n'
    out=HERE/'transfer.json'
    print(raw,end='')
    if opts.write:
        out.write_text(raw)
    elif out.exists():
        check(out.read_text()==raw,'transfer changed')
