"""Construct weighted transport data directly from the dyadic polynomial."""
import ast
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
RAW = ROOT / 'output/verification/inputs/rt/RefA.dat'
PIN = '5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
T,R = F(65,64),F(5,4)
MU = F(722873400,2**32)
CONFIG = {'primary':(58,174,(20,60,6,25),34887,93297),
          'sharp':(26,78,(1,1),2925,17355)}
S = 1<<48


def need(condition,label):
    if not condition:
        raise ValueError(label)


def read_coarse():
    text = RAW.read_bytes()
    need(sha256(text).hexdigest()==PIN,'coarse data')
    rows = text.decode('ascii').splitlines()
    need(len(rows)==34 and rows[:6]==['mu_MultiField','DyadicQ','TwoExp -32','coeff 722873400',
                                      'MultiField','num_comp 4'],'header')
    table = {}
    for a in range(4):
        i = 6+7*a
        need(rows[i:i+6]==['Field','TwoExp -70','off_m 0','off_n 0','num_m 41','num_n 101'],'shape')
        field = ast.literal_eval(rows[i+6])
        need(len(field)==41 and all(len(col)==101 for col in field),'table size')
        for m,col in enumerate(field):
            for n,(x,y) in enumerate(col):
                need(type(x)==type(y)==int,'table component')
                if x or y:
                    need(m%2==(a==3) and (a or n%2) and (m or y==0),'symmetries')
                    table[a,m,n]=(x,y)
    need(table[3,1,0][0]==0,'phase condition')
    return table


def coordinates(name):
    M,N,H,k,l = CONFIG[name]
    # Last coordinate is 0 real, 1 imaginary. Keep the replaced slot in place.
    low,high = [],[]
    for a in range(1,len(H)+1):
        for m in range(int(a==4),M+40,2):
            for n in range(int(a==1),N+100,2 if a==1 else 1):
                for part in range(2 if m else 1):
                    (low if m<M and n<N else high).append((a,m,n,part))
    need(len(low)==k and len(high)+k==l,'coordinate count')
    return np.asarray(low+high,dtype='<i4')


# Primary quadratic coefficient in quarter units, then the two factors.
QUAD = [[(4,'b','a'),(-4,'d','a'),(-8,'b','e'),(8,'f','g')],
        [(1,'a','a'),(-4,'a','c'),(8,'b','b'),(-4,'c','c')],
        [(4,'f','f'),(-4,'g','g'),(-4,'b','b'),(-1,'a','a'),(4,'a','c')],
        [(8,'b','f'),(-8,'c','g')]]
PAIR = [[(4,'b','z'),(-4,'d','z'),(-2,'a','h'),(-4,'e','h'),(4,'b','o'),(4,'d','o')],
        [(w,a,k) for k in ('h','o') for w,a in [(-2,'a'),(8,'b'),(-4,'c')]]
        +[(2,'a','z'),(-4,'c','z')]]
DIV = {'primary':[[0]*7,[1,0,2,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,0,2]],
       'sharp':[[0]*3,[1,0,0]]}


def derivative(name):
    alphabet = 'abcdefg' if name=='primary' else 'zho'
    rows = QUAD if name=='primary' else PAIR
    d = np.zeros((len(alphabet),len(rows),7),dtype=int)
    for r,row in enumerate(rows):
        for weight,u,v in row:
            d[alphabet.index(v),r,ord(u)-97]+=weight
            if name=='primary':
                d[alphabet.index(u),r,ord(v)-97]+=weight
    return d.tolist()


def sector(a,n):
    return 2*a-1+n%2 if a else 0


def make_tables(name,folder):
    tab = read_coarse()
    M,N,H,k,l = CONFIG[name]
    coords = coordinates(name)
    coords.tofile(folder/'index.i32')
    # Background Laurent coefficients with signed time and radius.
    by_mode = {}
    for (a,m,n),(x,y) in tab.items():
        for s in ((m,-m) if m else (0,)):
            for j in ((n,-n) if n else (0,)):
                by_mode.setdefault((s,j),[]).append((sector(a,n),x,y if s>=0 else -y))
    # Normalize once for the signed mode difference, then compensate the
    # negative input images in the matrix builder.
    der = derivative(name)
    kernel = np.zeros((len(der),len(H),81,N+101,2),dtype='<i8')
    for s in range(-40,41):
        base = S*T**s/2**72
        for j in range(-N,101):
            entries = by_mode.get((s,j),())
            div = 0
            if not s and j<0 and j%2:
                div = 2*MU*2**72*(-1)**((-j-1)//2)
                need(div.denominator==1,'division scaling')
                div = int(div)
            if not entries and not div:
                continue
            u = base*R**j
            for a,mat in enumerate(der):
                for r,row in enumerate(mat):
                    x = div*DIV[name][r][a]+sum(row[i]*x for i,x,y in entries)
                    y = sum(row[i]*y for i,x,y in entries)
                    if x or y:
                        kernel[a,r,s+40,j+N] = round(x*u),round(y*u)
    kernel.tofile(folder/'stencil.i64')
    # Combined reflection attenuation. Inputs without a reflection use one.
    reflect = np.array([[round((1<<61)*T**(-2*m)*R**(-2*n))
                         for n in range(N)] for m in range(M)],dtype='<i8')
    reflect.tofile(folder/'reflect.i64')
    scalar = np.zeros((len(H),41,101,2),dtype='<i8')
    if name=='primary':
        for m in range(41):
            for r in range(4):
                for part in range(2):
                    def field(a,n):
                        return tab.get((a,m,n),(0,0))[part]
                    # Differentiate in mu before normalizing. Compute division
                    # by solving for descending even coefficients of x times G.
                    quotient = 0
                    suffix = 0
                    for j in range(100,-1,-1):
                        if r==0 and j%2==0:
                            continue
                        if j%2==0:
                            prev = (0, field(0,j+1)+2*field(1,j+1),
                                    -field(0,j+1), 2*field(3,j+1))[r]
                            quotient = 2*prev-quotient
                        z = (j+1)*field(r,j)+suffix+(0 if j%2 else quotient)
                        suffix += 2*j*field(r,j)
                        scalar[r,m,j,part] = round(z*T**m*R**j*S/2**70)
    scalar.tofile(folder/'scalar.i64')
    return dict(input_sha256=PIN,stencil_max=int(np.max(np.abs(kernel))),
                scalar_max=int(np.max(np.abs(scalar))))
