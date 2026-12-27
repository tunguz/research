"""Exact signed Laurent convolution. The separate C++ helper only multiplies integers."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
import subprocess

# j is the radial angle mode, k the time mode.
STRIDE = 607
OFFSET = 60 + 34*STRIDE
WIDTH = 48
BITS = WIDTH*8
HALF = 1 << (BITS-1)
BITS_PER_FACTOR = 68
UNIT = 1 << BITS_PER_FACTOR


def require(test,msg):
    if not test:
        raise ValueError(msg)


def product(a,b,exe):
    if not a or not b:
        return 0
    def encode(v):
        x=abs(v).to_bytes((abs(v).bit_length()+7)//8,'little')
        return len(x).to_bytes(4,'little')+x
    raw=subprocess.run([exe],input=encode(a)+encode(b),capture_output=True,check=True).stdout
    c=int.from_bytes(raw,'little')
    # Independent modular check of transmission and byte order.
    require(c.bit_length() in [a.bit_length()+b.bit_length(),a.bit_length()+b.bit_length()-1],
            'product width')
    for p in (2**61-1,2**127-1):
        require(c%p==abs(a)%p*(abs(b)%p)%p,'multiplication checksum')
    return -c if (a<0)!=(b<0) else c


@lru_cache(None)
def bias(degree):
    return int.from_bytes(HALF.to_bytes(WIDTH,'little')*(2*degree*OFFSET+1),'little')


def coefficients(value,degree):
    s=value+bias(degree)
    n=2*degree*OFFSET+1
    require(0<=s and s.bit_length()<=BITS*n,'digit range')
    raw=s.to_bytes(WIDTH*n,'little')
    for j in range(0,len(raw),WIDTH):
        yield int.from_bytes(raw[j:j+WIDTH],'little')-HALF


@dataclass
class Series:
    exe: object
    degree: int
    real: int
    imag: int
    mass: int

    def __post_init__(self):
        require(0<=self.degree<=5 and 0<=self.mass<HALF,'signed radix capacity')

    def __add__(self,other):
        if type(other)==int:
            other=Series(self.exe,0,other,0,abs(other))
        if self.degree<other.degree:
            return other+self
        d=self.degree-other.degree
        shift=(OFFSET*BITS+BITS_PER_FACTOR)*d
        return Series(self.exe,self.degree,self.real+(other.real<<shift),
                      self.imag+(other.imag<<shift),self.mass+(other.mass<<(BITS_PER_FACTOR*d)))

    __radd__=__add__

    def __sub__(self,b):
        return self+(-1)*b

    def __mul__(self,b):
        if type(b)==int:
            return Series(self.exe,self.degree,self.real*b,self.imag*b,self.mass*abs(b))
        require(self.exe==b.exe,'helper identity')
        ac=product(self.real,b.real,self.exe)
        bd=product(self.imag,b.imag,self.exe)
        both=product(self.real+self.imag,b.real+b.imag,self.exe)
        return Series(self.exe,self.degree+b.degree,ac-bd,both-ac-bd,self.mass*b.mass)

    __rmul__=__mul__

    def norm(self):
        n=sum(abs(v) for z in (self.real,self.imag) for v in coefficients(z,self.degree))
        require(n<=self.mass,'unpacked coefficient sum')
        return F(n,UNIT**self.degree)


def radial(a):
    """Derivative in xi, returning scale 2^(-66) on a 2^(-64) input."""
    return [[-(2 if i else 1)*sum(j*a[j][k] for j in range(i+1,len(a),2))
             for k in range(69)] for i in range(len(a))]


def lift(exe,a,bits=64,temporal=False):
    require(bits in (64,66) and len(a)<=61 and all(len(row)==69 for row in a),'basis')
    scale=UNIT>>bits
    size=2*OFFSET+1
    re=[0]*size
    im=[0]*size
    for j,row in enumerate(a):
        den=2 if j else 1
        for k in range(-34,35):
            d=den*(2 if k else 1)
            require(scale%d==0,'dyadic scale')
            u=row[abs(k)]*(scale//d)
            v=(row[34+abs(k)]*(1 if k<0 else -1)*(scale//d) if k else 0)
            if temporal:
                u,v=-k*v,k*u
            for i in ((-j,j) if j else (0,)):
                idx=OFFSET+i+STRIDE*k
                re[idx]=u
                im[idx]=v
    def pack(x):
        buf=b''.join((v+HALF).to_bytes(WIDTH,'little') for v in x)
        return int.from_bytes(buf,'little')-bias(1)
    return Series(exe,1,pack(re),pack(im),sum(map(abs,re))+sum(map(abs,im)))


def residuals(exe,arrays,frequency):
    Q,q,k,a=[lift(exe,p) for p in arrays]
    dQ,dq,dk,da=[lift(exe,radial(p),66) for p in arrays]
    dt=lift(exe,arrays[0],temporal=True)
    numerator=(frequency[0]*UNIT).__floor__()
    delta=frequency[1]-F(numerator,UNIT)
    require(0<delta<F(2,UNIT),'frequency precision')
    w=Series(exe,1,numerator<<(BITS*OFFSET),0,numerator)
    eq1=dq+q-Q
    eq2=dk-(k+1)*(2*q*q-k)
    eq3=da-(k-1)*a
    force=(2*k-1)*Q+2*(k+1)*q*q*q-3*k*q
    eq4=w*dt+dQ-a*(dQ+force)
    price=dt.norm()*delta
    bounds=[eq1.norm(),eq2.norm(),eq3.norm(),eq4.norm()+price]
    return dict(frequency_floor_68=numerator,frequency_charge=str(price),
                residual=list(map(str,bounds)),
                radix_safety_bits=BITS-1-max(z.mass.bit_length() for z in (eq1,eq2,eq3,eq4)))
