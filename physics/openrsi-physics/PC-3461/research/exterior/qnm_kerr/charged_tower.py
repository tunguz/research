"""Inner/outer leading approximations at the superradiant frequency."""
import numpy as np
from scipy.special import loggamma as lg


def asymptotics(s,K):
    A=1+3*s
    Om=np.sqrt(1+.5/s)
    phi=s*np.sqrt(2*s*(1+s))
    eta=np.sqrt(K/A+K**2/(2*A*A)-.25)
    beta=K/A*np.sqrt((1+2*s)/(1+s))
    p=-.5+1j*eta
    a=K*Om/A
    logC=lg(-2j*eta)-lg(1-p+a)-lg(1-p-a)
    logD=logC.conj()-logC+lg(2j*eta)-lg(-2j*eta)+lg(.5-1j*(eta+beta))-lg(.5+1j*(eta-beta))
    angle=np.angle(np.exp(logD))
    k=1j*A*A/phi*np.exp((angle-1j*logD.real)/(2*eta))
    ratio=np.exp(-np.pi/eta)
    return k,ratio

if __name__=='__main__':
    for s in [1.4,.6]:
        for K in range(2,8):
            k,q=asymptotics(s,K)
            print(s,K,q,k,k*q,k*q*q,k*q**3)
