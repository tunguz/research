"""Exact scalar estimates adjacent to the terminal interval calculation."""
from fractions import Fraction as F


def check(test,msg):
    if not test:
        raise ValueError(msg)


def exp_upper(x):
    # Upper sum to order 40 and geometric majorant after reducing to [0,1].
    check(0 <= x <= 8,'scalar exponential')
    term = value = F(1)
    for j in range(1,41):
        term *= F(x,8*j)
        value += term
    v=(value+term)**8
    return F((v*10**30).__ceil__(),10**30)


class Triple(tuple):
    """Bounds on value, first differential and half the second differential."""
    def __new__(cls,v,d=0,e=0):
        return tuple.__new__(cls,(F(v),F(d),F(e)))

    def __mul__(self, other):
        if not isinstance(other,Triple):
            other=Triple(other)
        return Triple(*(sum(self[k]*other[j-k] for k in range(j+1)) for j in range(3)))

    __rmul__=__mul__

    def __add__(self, other):
        return Triple(*(x+y for x,y in zip(self,other,strict=True)))

    def cap(self,value):
        return Triple(min(self[0],F(value)),self[1],self[2])


def verify(stats, scale):
    result={}
    def less(key,x,limit):
        threshold=F(limit)
        check(0<=x<threshold,key)
        result[key]=dict(bound=str(x),strict_threshold=str(threshold))
    n,G,S,by=map(F,['3.84','1.65','5.19','1.6'])
    f,fy,fyy,fyyy=13,445,18000,1210000
    lo,hi=F('.21'),F('1.01')
    T=F('1.723')
    less('clock', T+(F('.516')-F('.513137'))*7/lo,'1.845')
    less('ratio_E_L2',1/lo**2,23)
    # Ray variables normalized by each integral's exact mass.
    rel=Triple(1,1,F(1,2))
    L=hi*rel
    U=Triple(30,lo**-2,0)*Triple(1,2,2)
    N=(F(1,2)*rel*rel*Triple(1,2,4)*U).cap(13)
    _,dg,d2g=hi**2*rel*rel*N*N
    g=7*Triple(1,dg,d2g+dg**2/2)
    j=(F(2,3)*rel*rel*rel*Triple(1,3,F(15,2))*g*N*N).cap(170)
    d=L*j
    p=g*N*N
    dy=2*L*(p+j)
    force=2*L*p*N+3*N*d
    force_y=L*(U+2*N)*(6*p+3*j)+L*N*(2*p+4*L*L*p*N*N+6*(p+j))
    zeta_rhs=L*d
    zeta_grad=L*dy
    m_rhs=L*L*L*force
    m_grad=L*L*L*force_y
    less('source_Hessian',2*max(zeta_rhs[2],m_rhs[2]),10**16)
    less('zeta_slope_gain',zeta_grad[1],5*10**8)
    # Background derivatives in physical and label coordinates.
    ny,nyy=F(fy,3),F(fyy,4)
    gy=2*n*n*G
    gyy=2*n*n*G+4*n*ny*G+2*n*n*gy
    b2=2*n*n*G+2*S
    b3=3*(2*n*ny*G+n*n*gy)
    b4=F(14,5)*(2*(ny*ny+n*nyy)*G+4*n*ny*gy+n*n*gyy)
    x1=8
    z1=2*b2*x1
    x2=x1*z1
    z2=2*(b3*x1*x1+b2*x2)
    x3=x1*(z1*z1+z2)
    z3=2*(b4*x1**3+3*b3*x1*x2+b2*x3)
    less('base_Z_y',z1,1200)
    L3=z3+3*z1*z2+z1**3
    M3=8*((2*z3+12*z1*z2+8*z1**3)*f+3*(2*z2+4*z1*z1)*fy*x1+
          6*z1*(fyy*x1*x1+fy*x2)+fyyy*x1**3+3*fyy*x1*x2+fy*x3)
    less('base_yyy',max(L3,M3),10**16)
    # Physical slope equation and its derivative on a unit wave.
    dn=F(1,2)
    dG=n*G
    dS=F(4,3)*G*n*dn+S*n
    # |delta b'| <= min(r dS,(dG+n)/r)
    less('delta_by_squared',dS*(dG+n),16**2)
    db2=4*n*dn*G+2*n*n*dG+2*dS
    c=6*n*n*G+3*S
    dc=12*n*dn*G+6*n*n*dG+3*dS
    Ry=c*(f+2*n)+2*n**3*G+4*n**5*G+3*b2*n
    dRy=dc*(f+2*n)+c*(1+2*dn)+6*n*n*dn*G+2*n**3*dG+4*(5*n**4*dn*G+n**5*dG)+3*(db2*n+b2*dn)
    less('slope_source',n*fyy+3*16*fy+2*b2+2*f*db2+dRy,150000)
    less('w_sX',fyy+(3*by+2)*fy+2*b2*f+Ry,10**5)
    less('slope_full',exp_upper(T)*F('.817')**3,'3.1')
    less('slope_short',exp_upper(F('2.8')*T),130)
    # Time variation and the conversion to L_y and M_y.
    less('ray_difference',38*105*F('1.85e-17'),'7.4e-14')
    e=F('7.4e-14')
    price=23+39+134+168
    less('physical_difference',price*e,'3.3e-11')
    u=F('3.3e-11')
    less('eigen_slope_error',(F('2.35e-13')+30*F('5.5e-14')+130*T*150000*u)/
         (F('100.15')-F('3.1')),'.000012')
    less('V_slope',F('29.4')+F('.000012'),30)
    less('u_X',exp_upper(F('2.8')*F('1.845'))*(F('.000012')+150000*u/F('2.8')),'.004')
    # The stated terminal caps are verified independently before this use.
    lv,mv,ly,my,ev=map(F,['.57','2.1','1.2','26','.29'])
    for k,th in [('L',lv),('M',mv),('Ly',ly),('My',my)]:
        check(stats[k] < scale*th,'terminal '+k)
    check(stats['E_min']>scale*ev,'terminal E')
    ez=5*10**8*e
    less('delta_Ly',ly*e+lv*ez,'.00006')
    less('delta_My',3*my*e+2*mv*ez+
         lv**3/ev**2*(F('.004')+(10**5+fyy+2*fy)*e)+
         2*lv*ly/ev*(u+(168+fy)*e),'.012')
    # Transient derivative bound with a common factor .04^i removed.
    z_init=F('29.4')+F('.028')*10**5+F('.014')*(2*fy+fyy)
    less('z0_slope',z_init/F('.99')+30,10**7)
    less('physical_transient',price*152,10**5)
    less('slope_induction',F('3.1')*10**14+130*T*150000*10**5,
         F('100.15')*10**14*F('.04'))
    dz_y=5*10**8*152
    dm_y=10**14+152*(m_grad[1]+2*1200*m_rhs[1])+2*m_rhs[0]*dz_y
    less('transient_tau',max(dz_y+152*zeta_rhs[1],dm_y+152*(1+m_rhs[1])),10**18)
    # Extension of a given weighted homogeneous row on the 10^-9 neighborhood.
    r,t=F('1e-9'),F('3.63e-14')
    r2,r3=exp_upper(2*r),exp_upper(3*r)
    dw=f*(r3-1)+23*r3*r
    dp=fyy*r+101*t*30+101**2*t*t*6
    jump=dw+dp+fy*r
    coeff=f+168+fy
    inc=23*(r3-1)+2*dw+coeff*(r2-1)+jump*r2
    less('homogeneous_row',(1410+41*38*inc)/(1-68*41*r),1412)
    less('unweighted_row',23+2*f+coeff+inc,700)
    less('with_displaced_weight',F(1410)/(1-68*41*r),1500)
    less('nominal_plus_forcing',F(stats['nominal'],scale)+41*700*F('5e-8'),53)
    return result
