"""Fixed input and exact conversion conventions for the Stage 2 gain calculation."""
from fractions import Fraction as F
from hashlib import file_digest, sha256
import json
import lzma
from pathlib import Path

from flint import arb, arb_mat

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT/'output/verification/inputs/rt/RefAplusB.dat.xz'
ANCHOR = ROOT/'review/trial-independent/anchor.json'
RT = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
DIRECTION = '7814be41b10554efe953e9d32eaa068026c42f8afa437e995506c0b9f48bb4bd'
BLOCKS = '2ede31ca6c72ed5daaaad46f8aea90e33873bb7c8e55ae6aab4f2aea33835f20'
N = 81
B = 256
BITS = 208
GRID = 152
POLY = 128


def check(test,reason):
    if not test:
        raise ValueError(reason)


def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def write(path,obj):
    path.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')


def read(path):
    return json.loads(path.read_text())


def floor(x, bits=GRID):
    m,e=map(int,x.lower().man_exp())
    e+=bits
    return m<<e if e>=0 else m>>(-e)


def ceil(x,bits=GRID):
    return -floor(-x,bits)


def interval(x,bits=GRID):
    return [floor(x,bits),ceil(x,bits)]


def ball(pair,bits=GRID):
    l,r=pair
    check(type(l) is int and type(r) is int and l<=r,'dyadic endpoints')
    return arb((l+r,-bits-1),(r-l,-bits-1))


def cap(x):
    return str(F(ceil(x),1<<GRID))


def eye(n=N):
    return arb_mat([[int(i==j) for i in range(n)] for j in range(n)])


def parameters():
    data=lzma.decompress(RAW.read_bytes())
    check(sha256(data).hexdigest()==RT,'RT input')
    rows=data.splitlines()
    check(len(rows)==34 and rows[2]==b'TwoExp -650' and rows[3].startswith(b'coeff ') and
          rows[13:19]==[b'Field',b'TwoExp -650',b'off_m 0',b'off_n 0',b'num_m 450',b'num_n 1350'],
          'raw scale and second field')
    v=int(rows[3][6:])
    check(rows[19].startswith(b'((('),'mean header')
    modes=rows[19][3:].split(b')),((',1)[0].split(b'),(')
    check(len(modes)==1350,'radial modes')
    mean=0
    for n,term in enumerate(modes):
        a,b=map(int,term.split(b','))
        check(b==0,'real mean')
        mean+=(1 if n==0 else 2)*a
    nu=arb((v,-650),(1,-277))
    # Even time indices of field two. Only the time mean remains over 2*pi.
    L=2*arb.pi()
    T=L*(nu-arb((mean,-650),(1,-277)))
    q0=(T-2*nu*L).exp()
    return dict(nu=nu,L=L,T=T,q0=q0,q_inner=q0*(L*9/200).exp(),q_forward=q0*(L*143/200).exp())


def complement():
    check(digest(ANCHOR)==DIRECTION,'anchor data')
    a=read(ANCHOR)
    check(len(a)==N and all(type(x) is int for x in a) and any(a),'direction')
    z=arb_mat([a])
    return eye()-(z.transpose()*z)/sum(x*x for x in a)
