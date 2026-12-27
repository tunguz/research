"""Full-cell physical sections by angular interpolation with rigorous curvature."""
from flint import acb as C
from math import comb
from templates import (R,H,KNOTS,diff,primitive,cheb_norm,check,decimal,
                       physical)
from bisect import bisect_left,bisect_right


def grid(n):
    check(n>0,'angular grid')
    y=[(1-(R(i)/n).cos_pi())/2 for i in range(n+1)]
    y[0]=R(0)
    y[-1]=R(1)
    check(all(a<b for a,b in zip(y,y[1:])), 'angle order')
    return y


def angles(row,n):
    """Value range over each angular cell y=(1-cos(t))/2."""
    check(len(row)<2*n,'DFT mesh')
    samples=C.dft([C((-1)**j*v) for j,v in enumerate(row)]+[C(0)]*(2*n-len(row)))
    err=(R.pi()/n)**2*sum((j*j*v.abs_upper() for j,v in enumerate(row)),R(0))/8
    fee=R(0,err.upper())
    return [p.real.union(q.real)+fee for p,q in zip(samples[:n],samples[1:n+1],strict=True)]


def field_envelope(coeff,n,radius,center,half):
    """Enclose a time derivative and the field itself on a parameter box."""
    zero=R(0)
    # shift the time variable, and charge the full variation of parameters
    # in a coefficient norm for the small higher orders.
    mid=[zero]*n
    dt=[zero]*n
    global_e=global_d=R(0)
    for i,plane in enumerate(coeff):
        for k in range(len(plane)):
            terms=[(plane[j],comb(j,k)*center**(j-k)) for j in range(k,len(plane))]
            size=max(len(a) for a,b in terms)
            shifted=[zero]*size
            for a,v in terms:
                for t,u in enumerate(a):
                    shifted[t]+=v*u
            f=half**k*radius**i
            g=k*half**(k-1)*radius**i if k else zero
            if i+k>2:
                mass=cheb_norm(shifted)
                global_e+=mass*f
                global_d+=mass*g
                continue
            vals=angles(shifted,n)
            ez=R(0,f.upper()) if i or k else R(1)
            dz=R(0,g.upper()) if i or k>1 else g
            mid=[u+v*ez for u,v in zip(mid,vals,strict=True)]
            dt=[u+v*dz for u,v in zip(dt,vals,strict=True)]
    a=R(0,global_e.upper())
    b=R(0,global_d.upper())
    return [x+a for x in mid],[500*(x+b) for x in dt]


def envelope(fields,n,radius,center,half):
    y=grid(n)
    L,M=fields
    Y=[[primitive(r) for r in plane] for plane in L]
    E=[[[sum(r)] for r in plane] for plane in Y]
    l,ld=field_envelope(L,n,radius,center,half)
    m,md=field_envelope(M,n,radius,center,half)
    h,hd=field_envelope(Y,n,radius,center,half)
    t,td=field_envelope(E,4,radius,center,half)
    return y,l,ld,m,md,h,hd,t[0],td[0]


def weight(v):
    check(len(KNOTS)==129 and min(KNOTS)*41>10000,'weight')
    a,b=max(R(0),v.lower()),min(R(1),v.upper())
    check(a<=b,'image')
    i=min(127,int((128*a).floor().unique_fmpz()))
    j=min(127,int((128*b).floor().unique_fmpz()))
    def interp(x,k):
        return (KNOTS[k]+(KNOTS[k+1]-KNOTS[k])*(128*x-k)).lower()
    cap=min(interp(a,i),interp(b,j),R(min(KNOTS[i+1:j+1],default=10000)))
    return (cap/10000).lower()


def rows(n,fields,target,tag):
    L,M=fields
    if not tag:
        radius=R('3.63e-6')*H
        limits=('.513137','.5131432')
    else:
        radius=R(1)
        limits=('.51284','.51315') if tag>0 else ('.51313','.51344')
    a,b=map(R,limits)
    y,l,ld,m,md,h,hd,E,Et=envelope(fields,n,radius,250*(a+b)-257,250*(b-a))
    Xc=[w/E for w in h]
    speed=1-Et/E
    low=min(v.lower() for v in l)
    check(low>R('.21') and E>R('.25') and Et<0 and speed>1,'clock or density')
    pad=R('1e-9')
    dr=R(0,3*pad)
    fac=R(0,pad).exp()
    # Enclose the target slope over every cell on the moving physical image.
    slopes=angles(diff(target[0]),n)
    for i,row in enumerate(target[1:],1):
        arr=angles(diff(row),n)
        slopes=[v+R(0,(u.abs_upper()*radius**i).upper()) for v,u in zip(slopes,arr,strict=True)]
    starts=[t.lower() for t in y]
    ends=[t.upper() for t in y]
    out=[]
    for i,X in enumerate(Xc):
        U=(X+dr).intersection(R('.5 +/- .5'))
        w=weight(U)
        j=max(0,bisect_left(ends,U.lower())-1)
        k=min(n,bisect_right(starts,U.upper()))
        check(j<k,'slope grid')
        s=slopes[j]
        for t in slopes[j+1:k]:
            s=s.union(t)
        W=E*m[i]/l[i]**2
        Wt=(Et*m[i]+E*md[i])/l[i]**2-2*W*ld[i]/l[i]
        Xt=(hd[i]-X*Et)/E
        f=(Wt+Xt*s)/speed
        Ea=E*fac
        la=l[i]*fac
        gain=Ea/la**2
        state=gain*(m[i]+R(0,pad))
        left=abs(state+f+(1-U)*s)/Ea
        right=abs(state+f-U*s)/Ea
        out.append((w,la,gain,2*abs(state),left,right,abs(f),U))
    return y,out,dict(L_min=decimal(low,18,True),E_min=decimal(E,18,True),
                      speed=decimal(speed,18,True),window=list(limits))


def response(y,out,vec=None):
    """Forcing envelopes bounded on equally spaced y cells."""
    if vec is not None:
        l,m=vec
        n=len(l)
        check(n==len(m)>0 and min(l+m)>=0,'response column')
    mass=[]
    channels=[]
    for j,(_w,la,*_) in enumerate(out):
        u=v=R(1)
        if vec is not None:
            i=max(0,int((n*y[j].lower()).ceil().unique_fmpz())-1)
            k=min(n,int((n*y[j+1].upper()).floor().unique_fmpz())+1)
            u=max(l[i:k])
            v=max(m[i:k])
        mass.append(((y[j+1]-y[j])*la*u).upper())
        channels.append((u,v))
    right=[R(0)]*len(out)
    for j in reversed(range(len(out))):
        right[j]=mass[j]+(right[j+1] if j+1<len(out) else 0)
    peak=left=R(0)
    for j,(w,la,gain,coeff,lw,rw,_,_X) in enumerate(out):
        u,v=channels[j]
        left+=mass[j]
        peak=max(peak,((gain*v+coeff*u+left*lw+right[j]*rw)/w).upper())
    return peak


def norms(y):
    _,d,q=physical()
    n=len(y)-1
    w=[weight(a.union(b)) for a,b in zip(y,y[1:])]
    return [max((v.abs_upper()/f).upper() for v,f in zip(angles(row,n),w,strict=True))
            for row in (d,q)]
