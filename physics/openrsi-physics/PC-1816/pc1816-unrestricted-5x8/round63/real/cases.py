"""Generate the finite tests for real subfamilies. Replay needs no SAT package."""
import gzip
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys


def groups(sizes):
    start = 0
    for n in sizes:
        yield list(range(start, start+n))
        start += n


class Test:
    def __init__(self, m, n):
        self.size = 0
        self.cl = []
        self.E = [[self.var() for j in range(n)] for i in range(m)]
        for a,b in combinations(self.E,2):
            for i,j in combinations(range(n),2):
                self.add(-a[i],-a[j],-b[i],-b[j])

    def var(self):
        self.size += 1
        return self.size

    def add(self,*c):
        self.cl.append(c)

    def lex(self,a,b):
        # prefix equal -> a <= b at the next character.
        same = self.var()
        self.add(same)
        for x,y in zip(a,b):
            self.add(-same,-x,y)
            old,same = same,self.var()
            self.add(-old,x,y,same)
            self.add(-old,-x,-y,same)

    def sides(self,a,b):
        x,y = list(groups(a)), list(groups(b))
        yield self.E,x,y
        yield list(zip(*self.E)),y,x

    def cover(self,m,g,h,cap):
        for row in m:
            for slots in h:
                for v in combinations(slots,cap+1):
                    self.add(*(-row[j] for j in v))
        for w in product(*g):
            y = [self.var() for _ in h]
            self.add(*y)
            for v,slots in zip(y,h):
                for j in slots:
                    self.add(-v,*(m[i][j] for i in w))


def residual(a,b,cap=2,nonreal=False):
    t = Test(sum(a),sum(b))
    for m,g,h in t.sides(a,b):
        for v in g:
            for i,j in zip(v,v[1:]):
                t.lex(m[i],m[j])
        for u,v in zip(g,g[1:]):
            if len(u)==len(v):
                def flat(s):
                    if m is t.E:
                        return [x for i in s for x in m[i]]
                    return [m[i][j] for j in range(len(m[0])) for i in s]
                t.lex(flat(u),flat(v))
        t.cover(m,g,h,cap)
        if nonreal:
            for v in g:
                if len(v)<=3:
                    for j in range(len(m[0])):
                        t.add(*(-m[i][j] for i in v))
    return t


def free_slots(a,b):
    # k live ordinary slots and two available extra slots.
    k,l = sum(a),sum(b)
    t = Test(k+2,l+2)
    for m,g,h in t.sides(a,b):
        z,u = sum(map(len,g)),sum(map(len,h))
        for v in g+[list(range(z,z+2))]:
            for i,j in zip(v,v[1:]):
                t.lex(m[i],m[j])
        for row in m:
            for v in h:
                for p in combinations(v,3):
                    t.add(*(-row[j] for j in p))
        for i,j in product(*g):
            # A pair unable to block either ordinary input must hit
            # every available extra slot.
            flags = []
            for v in h:
                c = t.var()
                flags.append(c)
                for e in v:
                    t.add(-c,m[i][e],m[j][e])
            for e in range(u,u+2):
                t.add(*flags,m[i][e],m[j][e])
    return t


def parity(ca,cb):
    t = Test(16,16)
    special = [8,9,12,13]
    for (m,g,h),cut in zip(t.sides([4]*4,[4]*4),(ca,cb)):
        for a,c in zip((8,12),cut):
            for i in [a,a+1]:
                for j in range(16):
                    if j not in special:
                        t.add(m[i][j] if j==c else -m[i][j])
            t.lex(m[a+2],m[a+3])
        for v in g[:2]:
            for i,j in zip(v,v[1:]):
                if i not in cut and j not in cut:
                    t.lex(m[i],m[j])
        t.cover(m,g,h,2)
    for i,j in product(special,repeat=2):
        hit = (i%2==j%2) ^ (i>=12 and j>=12)
        t.add(t.E[i][j] if hit else -t.E[i][j])
    return t


def cases():
    yield 'three-each',residual((3,4,4),(3,4,4),3)
    for a,b in [((3,),(1,4,4)),((3,),(2,3,4)),((3,),(3,3,3)),
                ((3,4),(2,4,4)),((3,4),(3,3,4)),
                ((2,4),(2,4)),((2,4),(3,3)),((3,3),(3,3))]:
        yield 'live',residual(a,b)
    pairs = list(combinations_with_replacement((2,3,4),2))
    for a,b in combinations_with_replacement(pairs,2):
        if a+b != (2,2,2,2):
            yield 'nonreal',residual(a,b,3,True)
    for a in [(2,4),(3,3),(3,4)]:
        yield 'extra',free_slots(a,(3,4))
    for a,b in combinations_with_replacement([(0,1),(0,4)],2):
        yield 'parity',parity(a,b)


def main():
    path = Path(__file__).with_name("proofs.gz")
    generate = sys.argv[1:] == ['--generate']
    if generate:
        from pysat.solvers import Solver
    with gzip.open(path,'wt' if generate else 'rt') as f:
        for i,(tag,t) in enumerate(cases()):
            if generate:
                with Solver(name='glucose4',bootstrap_with=t.cl,with_proof=True) as s:
                    assert s.solve() is False
                    proof = [c for c in s.get_proof() if not c.startswith('d')]
                print(i,tag,t.size,len(t.cl),len(proof),flush=True)
                print(len(proof),*proof,sep='\n',file=f)
            else:
                n = int(f.readline())
                print(tag,t.size,len(t.cl),n)
                for c in t.cl:
                    print(*c,0)
                for _ in range(n):
                    print(f.readline().strip())
        if not generate:
            assert f.read() == ''
            print('end')


if __name__=='__main__':
    main()
