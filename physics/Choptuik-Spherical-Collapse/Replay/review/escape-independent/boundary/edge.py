"""Taper, trace, critical clock and edge comparison from raw data."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
from flint import arb as R, arb_mat, acb as C, ctx
import face
from face import check, bounds, upper, lower, axis, phase, EPS
import field

HERE=Path(__file__).resolve().parent

def norms(raw):
    logwt=[(R(65)/64)**m for m in range(450)]
    ellwt=[(R(5)/4)**j for j in range(1350)]
    result=[]
    for i in (2,4):
        val=EPS+sum((abs(a)+abs(b))*(1+bool(m))*(1+bool(j))*logwt[m]*ellwt[j]
                    for (f,m,j),(a,b) in raw.items() if f==i)/phase.DEN
        check(val<6,'endpoint weighted mass')
        result.append(upper(val))
    return result


def ray_time(raw,nu,T,phi,n=520):
    # Integrate E up to the backward foot exp(-2 pi nu) in log(1+x).
    rho=(-2*R.pi()*nu).exp()
    d=(1+rho).log()
    h=d/nu
    ratio=R('1.03')
    eta=(ratio-1/ratio)/4
    check((eta*h/2).exp()<R(65)/64 and 2+4*((eta*d).exp()-1)<R(41)/20,'Gauss ellipse')
    check(n>=300,'quadrature order')
    poly={}
    for (f,m,j),(a,b) in raw.items():
        if f==2:
            poly.setdefault(m//2,[]).append((j,C(a,b)*(1+bool(m))*(1+bool(j))))
    # Evaluate dyadic polynomial on the quadrature nodes. Truncation is
    # charged over the real line separately for both angular and radial tails.
    kmax=86
    jmax=192
    tail=R(0)
    real_imag=[]
    for k,row in poly.items():
        for j,z in row:
            if k>kmax or j>jmax:
                tail+=abs(z)/phase.DEN
    for k in range(kmax+1):
        u=dict(poly.get(k,[]))
        real_imag.append([u.get(j,C(0)).real for j in range(jmax+1)])
        real_imag.append([u.get(j,C(0)).imag for j in range(jmax+1)])
    rule=[R.legendre_p_root(n,i,weight=True) for i in range(n)]
    nodes=[((x+1)/2,w/2) for x,w in rule]
    check(all(0<t<1 and w>0 for t,w in nodes) and sum(w for t,w in nodes).contains(1),'rule')
    def basis(t):
        xi=1-2*(-d*t).exp()
        p=[R(1),xi]
        for j in range(2,jmax+1):
            p.append(2*p[j//2]*p[(j+1)//2]-p[j%2])
        return p
    values=arb_mat(real_imag)*arb_mat([basis(t) for t,w in nodes]).transpose()
    total=R(0)
    for j,(t,w) in enumerate(nodes):
        base=C(0,phi-h*t).exp()
        v=C(0)
        for k in reversed(range(kmax+1)):
            v=base*v+C(values[2*k,j],values[2*k+1,j])
        total+=w*v.real
    cost=h*(tail+EPS+24*ratio**(-2*n)/(1-1/ratio))
    I=h*total/phase.DEN+R(0,cost.upper())
    Y=(1-rho)*(-I).exp()
    tau=-(1-Y).log()
    check(R('.513137')<tau<R('.513141'),'RT ray crossing '+str(tau))
    # A lower bound on J at every foot and an upper bound on the clock.
    t1=R('.4')
    y1=Y+rho*(1-(-nu*t1).exp())/3
    lim=T+t1*R('.304')
    check(0<y1<1 and -(1-y1).log()>R('.516') and lim<2,'RT ray extension')
    return dict(crossing=bounds(tau),S_upper=upper(lim),tail=upper(cost,40),nodes=n)


def collar(rows,nu):
    # Real trace derivatives from the endpoint modes, with Cauchy charges
    # on the optical pullback. No inverse-series tail is needed.
    radius=R('1e-4')
    length=R('1e-12')
    d=radius+length
    check((d/(1-d)/(2*nu)).exp()<R(65)/64 and 2+4*d/(1-d)<R(41)/20,'ray collar')
    def error(i):
        return R((1,1,2,6)[i])/radius**i
    def at(k,i):
        return sum(z.real for z in rows[k+'x'*i])+R(0,(error(i)*EPS).upper())
    b=at('b',0)
    ct=sum(z.real for z in rows['ct'])+R(0,100*EPS)
    check((R(1)/200).exp()<R(65)/64,'time disk')
    results={}
    for inside in (False,True):
        x=(-length).union(R(0)) if inside else R(0)
        def jet(k):
            return [at(k,i)+R(0,(6*length*error(i+1)).upper()) if inside else at(k,i)
                    for i in range(3)]+[R(0,(6*error(3)).upper())]
        c,cx,cxx,cxxx=jet('c')
        v,vx,vxx,vxxx=jet('v')
        u=1+x
        H=c/(nu*u)
        Hp=(cx/nu-H)/u
        Hpp=(cxx/nu-2*Hp)/u
        Hppp=(cxxx/nu-3*Hpp)/u
        E=R(0,(H.abs_upper()*length).upper()).exp() if inside else R(1)
        Y=(1-x)*E
        J=E+Y*H
        Jp=-H*E-J*H+Y*Hp
        Jpp=(H**2-Hp)*E-Jp*H-2*J*Hp+Y*Hpp
        Jppp=(-Hpp+3*H*Hp-H**3)*E-Jpp*H-3*Jp*Hp-3*J*Hpp+Y*Hppp
        check(J>3,'inverse collar')
        D=u*J
        Dp=J+u*Jp
        Dpp=2*Jp+u*Jpp
        Dppp=3*Jpp+u*Jppp
        scale=-1/(R(2).sqrt()*nu)
        n=scale*v/D
        nx=(scale*vx-Dp*n)/D
        nxx=(scale*vxx-Dpp*n-2*Dp*nx)/D
        nxxx=(scale*vxxx-Dppp*n-3*Dpp*nx-3*Dp*nxx)/D
        ny=-nx/J
        nyy=(nxx+Jp*ny)/J**2
        nyyy=(-nxxx-Jpp*ny+3*J*Jp*nyy)/J**3
        if inside:
            fyy=4*nyy+Y*nyyy
            check(fyy.abs_upper()<10**34,'collar derivative')
            results.update(fyy=upper(abs(fyy)),J=lower(J))
        else:
            Q,q,k,_=face.geometry(nu,b,c,v,cx,vx,ct)
            f=2*n+Y*ny
            fy=3*ny+Y*nyy
            check(q.overlaps(n) and Q.overlaps(f) and 0<k<R('.431'),'true-turn trace')
            results.update(f=bounds(f,45),fy=bounds(fy,45),q=bounds(q,45),k=bounds(k,45))
    return results,f,fy,q,k


def wave_bounds(data,jets):
    # Direct exact product and derivative in the Chebyshev basis.
    a=data['n_chebyshev']
    check(data['denominator']==1<<160 and len(a)==193 and all(type(v) is int for v in a),'mode')
    b=[0]*193
    for j,z in enumerate(a):
        for i in range(j-1,-1,-2):
            b[i]+=(1+bool(i))*j*z
    w=[4*x+2*y for x,y in zip(a,b,strict=True)]
    for i,y in enumerate(b[:-1]):
        w[i+1]+=y
        w[abs(i-1)]+=y
    check(jets['W0'].contains(R(sum((-1)**j*z for j,z in enumerate(w)))/2**161)
          and jets['W1'].contains(-R(sum((-1)**j*j*j*z for j,z in enumerate(w)))/2**160),
          'wave jet agreement')
    fac=(192*R('8e-50').sqrt()).exp()/2**161
    W=sum(map(abs,w))*fac
    Wp=2*sum(j*j*abs(z) for j,z in enumerate(w))*fac
    ca,cb=jets['ca'].abs_upper(),jets['cb'].abs_upper()
    check(W<R('1.45') and Wp<89 and ca<R('.028') and cb<R('.014'),'initial direction')
    def Z(r,f,fy,fyy,n,G,by,S,fs,bdiff):
        byy=2*(n*n*G+S)
        m=f+2*n
        fsy=(bdiff*fyy+(3*by+2)*fy+2*byy*f+2*n**3*G+6*n*n*m*G+
             4*r*r*n**5*G+3*byy*n+3*S*m)
        return W+ca*fs+cb*(f+r*fy),Wp+ca*fsy+cb*(2*fy+r*fyy)
    inner=Z(R(1),13,445,18000,R('3.84'),R('1.65'),R('1.60'),R('5.19'),168,1)
    r=1+R('2e-50')
    n=R(7)
    S=4*n*n/3
    by=r*S
    fs=2*R('.66')+(2*by+1)*R('.184')+4*r*n**3+3*by*n
    outer=Z(r,R('.184'),R('.66'),R(10)**34,n,R(2),by,S,fs,2)
    check(inner[0]<13 and inner[1]<1300 and outer[0]<100 and outer[1]<10**34,'section size')
    return dict(wave=upper(W),wave_derivative=upper(Wp),core=list(map(upper,inner)),
                collar=list(map(upper,outer)),alpha=upper(ca),beta=upper(cb))


def taper(f,fy,q,k):
    c=R('1e-50')
    r=1+2*c
    delta,delta1=R('4e-86'),R('4e-54')
    M=R(10)**34
    change=2*c*abs(fy)+2*c*c*M+delta
    slope=2*c*M+delta1
    check(abs(f)+change<R('.184') and abs(fy)+slope<R('.66') and
          R('1.65')*(4*c*r*49).exp()<2,'extension bootstrap')
    cancellation=abs(7*f/2+fy)
    L=r**4*(cancellation+7*change/2+2*c*abs(fy)+r*slope)
    B=2*c*L+delta
    check(cancellation<R('.01821') and L<R('.019') and B<R('.04')*c and
          abs(f)+B<R('.184') and delta<L*c/(1+c),'taper match')
    dif=2*L/5+R('.184')/(R(10).exp()-1)
    deriv=R('.46')+L+8*r*B/c+8*R('.184')*(-R(10)).exp()
    check(dif<R('.0077') and deriv<R('.77'),'exterior derivative')
    e=(R('3.84')+delta/4)*delta
    dk=(1+k)*(2*e).expm1()
    kh=k+dk
    check(k-dk>0 and kh<R('.431') and abs(q)+delta/2<R('.088'),'unit edge')
    b=2*f/3
    a=q+b
    error=delta/2+2*B/3+abs(b)*R(-6).exp()
    const=abs(a)+error
    mass=kh/(2*(1+kh))+((a*a-4*a*b/5+b*b/4).sqrt()+error)**2
    check(error<R('.00031') and const<R('.035') and mass<R('.1522'),'initial mass')
    return dict(max_parameter='4e-90',join_width='1e-50',cancellation=upper(cancellation),
                log_slope=upper(L),near=upper(B/c),derivative=upper(deriv),divided=upper(dif),
                k_shift=upper(dk,110),integral_error=upper(error),tail=upper(const),mass=upper(mass))


def critical(mass,windows):
    v=R(windows['interior'])
    curvature=4*v*v
    bondi=R('3.02')*(R('3.02')*R(mass)).exp()/R('.755')
    check(curvature>R('7.88') and bondi<R('6.34'),'critical member')
    return dict(curvature=lower(curvature),Bondi_duration=upper(bondi),
                condition='exterior first-contact and regular continuation on finite prefixes')


def run():
    with ctx.workprec(384):
        raw=phase.read()
        nu,T,phi=phase.run(raw)
        data=axis.MODE.read_bytes()
        check(sha256(data).hexdigest()==axis.MODE_SHA,'trial hash')
        mode=json.loads(data)
        grid=HERE/'field.json'
        bg=json.loads(grid.read_bytes())
        check(bg['rt']==phase.RAW_SHA256 and bg['shape']==[1536,640] and bg['bits']==144,
              'physical bounds')
        for name,cap in zip(field.NAMES,field.CAPS,strict=True):
            check(R(bg['bounds'][name])<R(cap),'physical cap '+name)
        measure=norms(raw)
        rows=face.traces(raw,nu,phi)
        join,f,fy,q,k=collar(rows,nu)
        axis_rows=axis.decompose(raw,nu,phi)
        jets=axis.jets(axis_rows,nu,mode)
        wave=wave_bounds(mode,jets)
        initial=taper(f,fy,q,k)
        clock=ray_time(raw,nu,T,phi)
        with ctx.workprec(176):
            edges=face.verify(rows,nu,T)
            check(R(edges['strip']['clock_upper'])<R('.304'),'clock upper')
            windows,_=axis.windows(axis_rows,nu,T)
            end=critical(initial['mass'],windows)
        return dict(result='PASS_GIVEN_RT_AND_CHART',rt=phase.RAW_SHA256,mode=axis.MODE_SHA,
                    field=sha256(grid.read_bytes()).hexdigest(),nu=bounds(nu,74),T=bounds(T,74),
                    phi=bounds(phi,74),mass_2_4=measure,clock=clock,turn=join,direction=wave,
                    initial=initial,critical=end,face=edges)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    op=cli.add_mutually_exclusive_group()
    op.add_argument('--check',action='store_true')
    op.add_argument('--write',action='store_true')
    args=cli.parse_args()
    dest=HERE/'edge.json'
    raw=json.dumps(run(),indent=2)+'\n'
    if args.write:
        dest.write_text(raw)
    else:
        check(dest.read_text()==raw,'edge result changed')
    print(raw,end='')
