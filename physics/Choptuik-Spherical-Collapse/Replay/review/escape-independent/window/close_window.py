"""Enclose the transient, small return map and prelaunch edge estimates."""
from fractions import Fraction as Q
import argparse
from profiles import R,ctx,upper,check,sha256,json,HERE

PARENT=HERE.parent
SPECTRAL=PARENT.parent/'spectral-independent/certificate.json'
RETENTION=PARENT.parent/'retention-independent/certificate.json'


def triple(a,*args):
    for b in args:
        if isinstance(b,tuple):
            a=tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(3))
        else:
            a=tuple(v*b for v in a)
    return a


def add(*args):
    return tuple(map(sum,zip(*args,strict=True)))


def derivative_bounds():
    # Relative triples bound both derivatives, with the second divided by 2.
    s=(Q(1),Q(1),Q(1,2))
    l=triple(s,Q('1.01'))
    u=triple((30,Q('.21')**-2,0),(1,2,2))
    n=triple(s,s,u,(1,2,4),Q(1,2))
    n=(13,*n[1:])
    _,a,b=triple(l,l,n,n)
    g=triple((1,a,b+a*a/2),7)
    j=triple(s,s,s,(1,3,Q(15,2)),g,n,n,Q(2,3))
    j=(170,*j[1:])
    d=triple(l,j)
    Gn=triple(g,n,n)
    F=add(triple(l,Gn,n,2),triple(n,d,3))
    dy=triple(l,add(Gn,j),2)
    Fy=add(triple(l,add(u,triple(n,2)),add(triple(Gn,6),triple(j,3))),
           triple(n,l,add(triple(Gn,8),triple(l,l,Gn,n,n,4),triple(j,6))))
    Z=triple(l,d)
    M=triple(l,l,l,F)
    hess=2*max(Z[2],M[2])
    Zyp=triple(l,dy)[1]
    Myp=triple(l,l,l,Fy)[1]
    check(hess<10**16 and Zyp<5*10**8,'Hessian')
    zy=152*Zyp
    my=10**14+152*Myp+2*1200*M[1]*152+2*M[0]*zy
    Dt=max(zy+152*Z[1],my+152*(1+M[1]))
    check(Dt<10**18,'transient ray time derivative')
    return dict(hessian=up(hess),log_slope=up(Zyp),transient=up(Dt))


def physical():
    N,G,S,F=map(Q,('3.84','1.65','5.19','13'))
    dy=Q(445,3)
    dyy=Q(18000,4)
    Gy=2*N*N*G
    Gyy=Gy+2*(2*N*dy*G+N*N*Gy)
    b2=2*(N*N*G+S)
    b3=3*(2*N*dy*G+N*N*Gy)
    b4=3*(2*(dy**2+N*dyy)*G+4*N*dy*Gy+N*N*Gyy)
    z1=2*b2*8
    x2=8*z1
    z2=2*(b3*8**2+b2*x2)
    x3=8*(z1**2+z2)
    z3=2*(b4*8**3+3*b3*8*x2+b2*x3)
    l3=z1**3+3*z1*z2+z3
    m3=8*(F*(8*z1**3+12*z1*z2+2*z3)+3*445*8*(4*z1**2+2*z2)+
          6*z1*(18000*64+445*x2)+1210000*8**3+3*18000*8*x2+445*x3)
    check(max(l3,m3)<10**16 and z1<1200,'derivative budget')
    ds=2*G*N/3+S*N
    cost=(2*b2+18000*N+(10*N*N*F+16*N**3+4*N**5)*G*N+
          ((20*N*F+48*N**2+20*N**4)*G+12*S)/2+6*N*N*G+3*S+(3*445+7*F+12*N)*ds)
    fsy=(18000+3*Q('1.6')*445+2*b2*F+2*N**3*G+6*N**2*G*(F+2*N)+4*N**5*G+
         3*b2*N+3*S*(F+2*N))
    check(cost<150000 and fsy<100000,'slope forcing')
    check(R('1.723').exp()*R('.817')**3<R('3.1') and
          (R('1.723')*R('2.8')).exp()<130,'slope propagation')
    q=38*105*Q('1.85e-17')
    check(q<Q('7.4e-14'),'wave at launch')
    d=q*(23+39+134+168)
    check(d<Q('3.3e-11'),'physical variation')
    initial=(Q('2.35e-13')+30*Q('5.5e-14')+130*Q('1.723')*150000*d)/(Q('100.15')-Q('3.1'))
    check(initial<Q('.000012'),'initial slope')
    all_s=(R('2.8')*R('1.845')).exp()*(R('.000012')+R('1.845')*150000*R('3.3e-11'))
    check(all_s<R('.004'),'all slopes')
    zy=5*10**8*q
    ly=Q('1.2')*q+Q('.57')*zy
    my=(3*26*q+2*Q('2.1')*zy+Q('.57')**3/Q('.29')**2*
        (Q('.004')+(100000+9000+2*445)*q)+
        2*Q('.57')*Q('1.2')/Q('.29')*(d+(168+Q(445,2))*q))
    check(ly<Q('.00006') and my<Q('.012'),'terminal slope variation')
    return dict(physical_cost=up(cost),s_time=up(fsy),l3=up(l3),m3=up(m3),
                V_gap_slope=up(initial),whole_slope=upper(all_s,18),L_gap=up(ly),M_gap=up(my))


def up(x):
    q=-(-x*10**50//1)
    return str(q)+'e-50'


def spectral(s,t):
    v=s['dominant']
    check(Q(v['tangent'])<Q('1.85e-17') and Q(v['mu_error'])<Q('5.5e-14'),'line error')
    lo,hi=map(Q,v['mu'])
    check(Q('100.15346556405215')<lo<hi<Q('100.15346556405224'),'multiplier')
    check(Q(s['circle']['inner_power_prefactor'])<136000000 and
          Q(s['forward']['operator_norm'])<2010 and Q(v['sharper_remainder'])<3800,'spectral inputs')
    check(Q('2.87')<Q(s['gauge'][0])<Q(s['gauge'][1])<Q('2.88') and
          Q('2.88')/lo<Q('.0288'),'relative gauge')
    err=Q('1.12e-15')
    check(Q(t['section']['eta_error'])<err and Q(v['overlap_error'])<err,'overlap')
    ca,cb=[list(map(Q,t['section']['jets'][k])) for k in ('ca','cb')]
    check(max(abs(x-y) for x in ca for y in cb)<Q('.015') and
          max(map(abs,cb))<Q('.014'),'section angle')
    B=136000000+(4020+Q('3.88'))*(3800+136000000)/Q('1.87')
    rate=(B*105*Q('1.85e-17')+Q('.015')*132+Q('.014')*77)/(1-err)
    check(rate<4,'weighted discrepancy')
    check((23+39+134+168)*152<10**5,'converted linear wave')
    check((Q('3.1')*10**14+130*Q('1.723')*150000*10**5)<lo*10**14*Q('.04'),
          'derivative induction')
    return dict(transient=up(rate),operator_allowance=up(B))


def early():
    # Direct expansion at the unperturbed crossing of the true state.
    check(Q('.0003624')/Q('100.15')**20<Q('4e-44'),'early time')
    check(38*8<456 and Q('3.09')+4+3*10**26*Q('4e-44')<8,'early bootstrap')
    check(456<Q('3.30')*140 and 140*Q('4e-44')<Q('1e-13'),'early clock')
    check(5*140+456<1200 and 24*140+456<4000,'displacement')
    check(20/Q('.20')+9/(2*Q('.19')**2)+Q('5e-8')<300,'log Taylor')
    Cp=300+140*100+250*140**2//2
    Cd=198*10**16*456*152+140*10**18
    z=1200
    H=15*10*z*z+2*23*3*z*4000+18000*z*z+445*6*z*z+170*z*z
    m=Q('100.16')
    c0=41*(700*Cp+Q(H,2)+m*30*z+m*m)
    c1=41*(700*Cd+m*10**14*z)
    l=Q('100.15')**2
    d=Q('.15')
    check(1500<d*l and c0<2*10**9*l and c1<10**26*l,'transient forcing')
    check(Q('.192')+2*10**9/(1-d)<3*10**9 and d/(d-Q('.04'))<2,'series')
    b=3*10**9+2*10**26*d**22
    linear=4*Q('.0288')**23*m**20/Q('.000003303125')
    check(b+linear<5*10**10,'initial reset')
    return dict(regular=up(c0/l),decaying=up(c1/l),transient_tail=up(b),
                linear_tail=up(linear),total=up(b+linear))


def extension():
    # Row extensions for the corrected and the exact solution paths.
    r=R('1e-9')
    w=13*(3*r).expm1()+23*r
    check(w<R('2e-7'),'wave increment')
    delta=R('3.63e-14')
    check(18000*r+101*delta*30+101**2*delta**2*6<R('2e-5'),'profile slope')
    extra=38*41*(23*(3*r).expm1()+2*w+2*((2*r).exp()*(w+r*445+R('2e-5'))+
                                             630*(2*r).expm1()))
    row=(1410+extra)/(1-68*41*r)
    check(row<1412 and 23+30+15+168+446<700,'extended row')
    return dict(row=upper(row,18),coarse=41*700)


def window(negative):
    m=Q('100.15')
    u=Q('.0003624' if negative else '.0003322')
    param='-3.39e-90' if negative else '3.11e-90'
    p0=abs(Q(param))
    turn43=p0*(1+Q('1.12e-15'))*Q('100.15346556405224')**43
    check(turn43<u and Q('.000003303125')<u/Q('100.16'),'index')
    vals={}
    e=Q(5*10**10)
    largest=Q(0)
    for i in range(21,4,-1):
        r=u/m**(i-1)
        er=r*e
        inp=r*(Q('3.0824')+Q('1.95e-15')+r*Q('.192')+er)
        vals[i]=dict(r=up(r),E=up(e),in_weight=up(inp))
        largest=max(largest,inp)
        if i==5:break
        check(r<Q('3.63e-14') and 38*er+r*Q('5e-8')<Q('4e-13'),'clock displacement')
        check(r*38*4+Q('24e-13')+r*Q('4e-13')<Q('1e-9'),'state displacement')
        check(41*700*Q('5e-8')+Q('52.732')<53,'total constant')
        e=-(-((53+1412*e)/m**2)*10**20//1)*Q(1,10**20)
    check(e<Q('.015'),'seed')
    target=Q('1.12e-11' if negative else '1.018e-11')
    check(largest<target and 38*largest<Q('1e-9'),'prelaunch')
    tails=[]
    for i in range(4,11):
        h=max(Q('3.2e-43'),*(Q(vals[j]['in_weight']) for j in vals if j>i))
        eps=R("34.75")*R(up(h))
        check(eps<R('1e-9') and R('.21')*(R('.516')-R('.513141'))>eps,'edge bracket')
        w=eps*((R('.516')+R('2.2')*(R('1.723')+eps)+3*eps).exp()+134+168)+13*(3*eps).expm1()
        k=R('1.65')*((R('3.84')+w/4)*w).expm1()
        factor=100**(i-4)
        check(w*factor<R('1.7e-7') and k*factor<R('1.1e-6'),'edge history')
        tails.append(dict(through_n_minus=i,Q=upper(w,34),q=upper(w/2,34),k=upper(k,34)))
    return dict(parameter=param,step43=up(turn43),resets=vals,seed=up(e),edges=tails)


def run():
    receipt={}
    def read(path):
        blob=path.read_bytes()
        receipt[str(path.relative_to(PARENT.parent))]=sha256(blob).hexdigest()
        return json.loads(blob)
    spec,t=read(SPECTRAL),read(RETENTION)
    edge=read(PARENT/'boundary/edge.json')
    field=read(PARENT/'boundary/field.json')
    flow=read(PARENT/'flow/base.json')
    shape=read(PARENT/'flow/small.json')
    profile=read(HERE/'profiles.json')
    turn=read(HERE/'transfer.json')
    check(edge['field']==receipt['escape-independent/boundary/field.json'] and
          profile['flow']==receipt['escape-independent/flow/base.json'] and
          turn['profiles']==receipt['escape-independent/window/profiles.json'],'chain')
    check(edge['mode']==profile['hashes']['mode']==t['mode'] and edge['rt']==t['rt']==field['rt'],'RT and trial')
    check(Q(edge['clock']['S_upper'])<Q('1.845') and Q(edge['clock']['crossing'][1])<Q('.513141')
          and Q(edge['T'][1])<Q('1.723'),'clock bounds')
    def cap(source,entries):
        check(all(Q(source[k])<Q(str(v)) for k,v in entries.items()),'source cap')
    cap(field['bounds'],dict(f=13,fy=445,fyy=18000,fyyy=1210000,n='3.84',G='1.65',by='1.6',
                             S='5.19',fs=168,slope=134))
    cap(profile['bounds'],dict(W='3.0824',Wy=30,Q='.192',Qy=6,A=132,C=77,embedding=105,foot='.817',
                               residual='2.35e-13',terminal=1410,base='2e-39',base_y='1e-34'))
    cap(turn,dict(price='52.732'))
    check(Q(turn['clock'][0])>Q('3.30') and Q(turn['E'][0])>Q('.29'),'time interval')
    cap(turn['peaks'],{0:'.57',1:2,2:20,6:'2.1',8:20,12:5,13:'1.2',14:26,15:5,16:24,17:100,18:100,
                       19:60,20:250})
    cap(flow['domain'],{2:13,3:30,4:7,14:170})
    cap(flow['peaks'],{0:'1e-17',1:'1e-17',4:'34.75',5:'34.75',6:198,7:198})
    check(Q(flow['domain'][1])>Q('.21') and Q(flow['guard'])>Q('1.09e-9'),'tube')
    check(Q(shape['radius'])==Q('3.63e-14') and Q(shape['d'])==0,'corrected radius')
    cap(shape['peaks'],{4:'5e-8',5:'5e-8'})
    check(Q(shape['domain'][0])<Q(shape['guard']),'corrected guard')
    with ctx.workprec(192):
        return dict(status='PASS_GIVEN_RT_SPECTRAL_AND_RAY_COMPARISONS',sha256=receipt,
                    geometry=physical(),derivatives=derivative_bounds(),spectral=spectral(spec,t),
                    early=early(),extension=extension(),positive=window(False),negative=window(True))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    result=run()
    txt=json.dumps(result,indent=2)+'\n'
    path=HERE/'certificate.json'
    if parser.parse_args().write:path.write_text(txt)
    else:check(path.read_text()==txt,'window changed')
    print(txt,end='')
