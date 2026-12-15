"""Independent radial transfer on the j=2 neutral sector of equal-spin Kerr-AdS5."""
import numpy as np
from generated import matrix

def system(u, sigma, s=7/5):
    y=np.exp(u)
    x=y+s
    c=s*s*(1+2*s)
    a=x+1+2*s
    H=x*x+c
    N=0.5*np.sqrt(x/a)
    z=sigma*np.sqrt(H/a)/y
    l=2/np.sqrt(x)
    p=2*np.sqrt(H/x)/x
    r=y/(2*x)
    d=x*y/H-r
    A=1+y/(2*a)-x*y/H
    b=4*N*np.sqrt(2*s*(1+s)**2*c)/H
    R=np.asarray(matrix(p,l,z,N,-A/N,d/N,r/N,b/(2*N),A,d,b,r))
    return R,z
eye=np.eye(20)
def charts():
    I=list(range(5))+list(range(10,15))
    F=list(range(5,10))+list(range(15,20))
    OUT=eye[F+I]
    S=eye.copy()
    for j in (1,11):
        S[j]=eye[j]-eye[j+1]
        S[j+1]=eye[j]+2*eye[j+1]
    J=[1,4,7,8,9]
    T=[5,0,6,3]
    IN=S[T+[12]+[2]+[j+10 for j in T]+J+[j+10 for j in J]]
    return (OUT,np.linalg.inv(OUT)),(IN,np.linalg.inv(IN))

OUT,IN=charts()
def operator(u,sigma,chart,s=7/5,full=False):
    R,z=system(u,sigma,s)
    A,B=chart
    W=R[:5,5:]@B[:,5:]
    C=-np.linalg.solve(W[:,:5],W[:,5:])
    E=B[:,5:10]@C+B[:,10:]
    X=-np.linalg.solve(A[:5]@R[5:,:5],A[:5]@R[5:,5:]@E)
    M=R[5:,5:].dot(E) + R[5:,:5].dot(X)
    if full:
        return A[10:]@M,E,R[5:,:5],M
    return A[10:]@M

def change(u,sigma,old,new,s=7/5):
    M,E,G,_=operator(u,sigma,old,s,True)
    A,B=new
    return A[10:]@(E-G@np.linalg.solve(A[:5]@G,A[:5]@E))

def check(sigma=0.00282):
    for t in [-13,-11,-10,-9,-8,-7,-6,-5,-4,0,3,8,12,16]:
        chart=IN if t<-6 else OUT
        M,E,G,D=operator(t,sigma,chart,full=True)
        dE=operator(t+1j*1.e-16,sigma,chart,full=True)[1].imag/1.e-16
        res=dE+E@M-D
        err=np.linalg.norm(res)/np.linalg.norm(D)
        assert err<5.e-12
        print(t,"relative full evolution error %.3g"%err)
        if -9<=t<=-5:
            T=change(t,sigma,IN,OUT)
            dT=change(t+1j*1.e-16,sigma,IN,OUT).imag/1.e-16
            lhs=dT+T@operator(t,sigma,IN)
            rhs=operator(t,sigma,OUT)@T
            defect=np.linalg.norm(lhs-rhs)/np.linalg.norm(rhs)
            assert defect < 5.e-10
            print('   relative change-of-gauge error %.3g'%defect)

if __name__=='__main__':
    check()
