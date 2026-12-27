"""Direct all-mode optical integrals by complex Chebyshev moments, no derivative premise."""
from math import factorial
from verify import F,rt,check,UNIT,mean_integral,A

B=1<<2816
S=1<<200


def logtwo():
    check(B<3**2048,'log remainder')
    return sum(2*B//((2*j+1)*3**(2*j+1)) for j in range(1024))


def base(omega):
    x=omega*logtwo()//S
    check(0<x<3*B and omega<4*S and 27*3**513*B<factorial(513),'series domain')
    u,v=B,0
    for k in range(512,0,-1):
        u,v=B+x*v//(B*k),-x*u//(B*k)
    return u,v


def moments(N,L,phase):
    """M_j = 2^(-i L/S) int_1^2 T_j(1-r) r^(i L/S-1) dr in units 1/B."""
    a,b=phase
    def quotient(x,y,n):
        h=n*S
        den=h*h+L*L
        return (x*h+y*L)//den,(y*h-x*L)//den
    if L==0:
        x,y=logtwo(),0
    else:
        x,y=quotient((B-a)*S,-b*S,0)
    yield x,y
    u,v=quotient((x-B)*S,y*S,1)
    yield u,v
    x,y,u,v=u,v,*quotient((B+a+4*u-2*x)*S,(b+4*v-2*y)*S,2)
    yield u,v
    for j in range(3,N):
        # Multiply the three-term recurrence by j-2 before dividing.
        d=j-2
        h=(d+j)*(1,0,-1,0)[j%4]
        z=(-h*a-2*(-1)**j*B+d*j*(2*u-x))*S-j*L*y
        w=(-h*b+d*j*(2*v-y))*S+j*L*x
        s,t=quotient(z,w,j)
        x,y,u,v=u,v,s//d,t//d
        yield u,v


def compare(fields,nu0):
    check(6*nu0>1 and 4*nu0<1 and B>(1<<344)*7**1350//2**1350,'direct precision')
    # Use one rounded reciprocal for all finite modes.
    omega=S//(2*nu0)
    check(type(omega)==int and 2*S<omega<4*S,'frequency')
    c,s=base(omega)
    a,b=B,0
    discrepancy=mass=0
    count=0
    for m in range(450):
        if m%2==0:
            row=fields[2][m]
            x=y=0
            for (r,i),(u,v) in zip(row,moments(len(row),m*omega,(a,b)),strict=True):
                x+=r*u-i*v
                y+=r*v+i*u
                mass+=abs(r)+abs(i)
            if m==0:
                direct=F(x,B*UNIT)
                q=mean_integral(row)
                check(y==0 and F(q.l,A)<=direct<=F(q.u,A),'mean quadrature')
            else:
                r,i=map(sum,zip(*row))
                p,t=(sum(col[::4])-sum(col[2::4]) for col in zip(*row))
                h,k=r*B-p*a+t*b,i*B-p*b-t*a
                # nu0^{-1} replaced consistently by 2*omega/S.
                dx=m*omega*x-S*k
                dy=m*omega*y+S*h
                discrepancy+=2*(abs(dx)+abs(dy))//m+2
            count+=1
        a,b=(a*c-b*s)//B,(b*c+a*s)//B
    check(count==225 and mass<3*UNIT,'trace budget')
    cost=F(discrepancy,B*S*UNIT)
    check(cost<F('1e-52'),'nonconstant trace correspondence')
    return count,cost


if __name__=='__main__':
    nu0,fields=rt.read()
    n,difference=compare(fields,nu0)
    print(n,'direct modes, nonconstant sum discrepancy',float(difference))
