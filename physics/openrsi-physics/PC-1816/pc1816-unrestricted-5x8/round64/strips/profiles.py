"""Generate 72 exact support tests for a real family of one plus two inputs."""

from itertools import combinations, combinations_with_replacement, product

SLOTS = range(16)
GROUPS = [tuple(range(i,i+4)) for i in range(0,16,4)]


class Formula:
    def __init__(self):
        self.n = 0
        self.clauses = []
        self.E = [[self.new() for j in SLOTS] for i in SLOTS]
        for a,b in combinations(self.E,2):
            for i,j in combinations(SLOTS,2):
                self.add(-a[i],-a[j],-b[i],-b[j])

    def new(self):
        self.n += 1
        return self.n

    def add(self,*clause):
        self.clauses.append(clause)

    def lex(self,a,b):
        same = self.new()
        self.add(same)
        for x,y in zip(a,b):
            self.add(-same,-x,y)
            old,same = same,self.new()
            self.add(-old,x,y,same)
            self.add(-old,-x,-y,same)

    def side(self,m,a,b,witness):
        # First n slots of a group with n positive are marked nonreal.
        # The other slots of those groups need no reality specification.
        real = [j for h,n in zip(GROUPS,b) for j in h[n:]
                if not witness or n==0]
        marked = [j for h,n in zip(GROUPS,b) for j in h[:n]]
        # On the slow triple profiles sort by the restricted subtable first.
        priority = not witness and (0,0,3,3) in (a,b) and any(
            x in (a,b) for x in ((0,2,3,3),(0,2,3,4),(0,3,3,3),(0,3,3,4)))
        order = marked+real if priority else SLOTS
        for row in m:
            for h in GROUPS:
                for c in combinations(h,3):
                    self.add(*(-row[j] for j in c))
        for g,n in zip(GROUPS,a):
            for i in g[:n]:
                for u,v in combinations(real,2):
                    self.add(-m[i][u],-m[i][v])
            if n==2:
                for v in real:
                    self.add(-m[g[0]][v],m[g[1]][v])
                    self.add(m[g[0]][v],-m[g[1]][v])
                for v in marked:
                    self.add(-m[g[0]][v],-m[g[1]][v])
            if n==3:
                for v in real:
                    for i,j in combinations(g[:n],2):
                        self.add(-m[i][v],-m[j][v])
            for i,j in zip(g,g[1:]):
                free = i!=g[0] if n else (
                    (m is self.E and i==2) or (m is not self.E and i>=4))
                if j!=g[0]+n and (not witness or free):
                    self.lex([m[i][k] for k in order],[m[j][k] for k in order])
        def flat(g):
            if m is self.E:
                return [m[i][j] for i in g for j in order]
            return [m[i][j] for j in order for i in g]
        for g,h,x,y in zip(GROUPS,GROUPS[1:],a,a[1:]):
            if x==y and not witness:
                self.lex(flat(g),flat(h))
        for word in product(*GROUPS):
            flags = [self.new() for h in GROUPS]
            self.add(*flags)
            for flag,h in zip(flags,GROUPS):
                for j in h:
                    self.add(-flag,*(m[i][j] for i in word))

    def reductions(self,a,b):
        # The sole Alice core group is first. Bob's core is the first two.
        e = self.E
        left = [g[:n] for g,n in zip(GROUPS,a) if n]
        right = [g[:n] for g,n in zip(GROUPS,b) if n]
        side = {}
        for p in sum(left,()):
            side[p] = self.new()
            for j in range(8):
                self.add(-e[p][j],side[p] if j<4 else -side[p])

        for rows in product(*left):
            flags = [self.new() for h in right]
            good = self.new()
            self.add(*flags,good)
            for flag,h in zip(flags,right):
                for j in h:
                    self.add(-flag,*(e[i][j] for i in rows))
            for i in rows:
                self.add(-good,*(e[i][j] for j in range(8)))
            for p,q in combinations(rows,2):
                for j in range(8):
                    self.add(-good,-e[p][j],-e[q][j])
                self.add(-good,side[p],-side[q])
                self.add(-good,-side[p],side[q])

        for i,j in product(*right):
            flags = [self.new() for h in left]
            good = self.new()
            self.add(*flags,good)
            for flag,h in zip(flags,left):
                for k in h:
                    self.add(-flag,e[k][i],e[k][j])
            for p in [i,j]:
                self.add(-good,*(e[k][p] for k in range(4)))
            for k in range(4):
                self.add(-good,-e[k][i],-e[k][j])


def formula(a,b,witness):
    t = Formula()
    t.side(t.E,a,b,witness)
    t.side(list(zip(*t.E)),b,a,witness)
    return t


def compatible(aa,bb):
    a,b = (0,)+aa,(0,0)+bb
    t = formula(a,b,True)
    e = t.E
    # Fix a compatible marked choice and the forced pattern of real hits.
    for p,h in zip((4,8,12),(1,2,3)):
        t.add(e[p][h])
    for p,h in zip((0,1),(8,12)):
        t.add(e[p][h])
    for p in (2,3):
        t.add(e[p][0])
    for p,h in product((4,8,12),(8,12)):
        t.add(-e[p][h])
    # A substitute marked answer with a different real hit set cannot work.
    for g,n in zip(GROUPS[1:],aa):
        if n==3:
            for p in g[1:3]:
                t.add(e[p][8],e[p][12])
    for g,n in zip(GROUPS[2:],bb):
        if n==3:
            for p in g[1:3]:
                t.add(e[4][p],e[8][p],e[12][p])
    t.reductions(a,b)
    return t


def incompatible(aa,bb):
    a,b = (0,)+aa,(0,0)+bb
    t = formula(a,b,False)
    for m,x,y in ((t.E,a,b),(list(zip(*t.E)),b,a)):
        u = [g[:n] for g,n in zip(GROUPS,x) if n]
        v = [g[:n] for g,n in zip(GROUPS,y) if n]
        for w in product(*u):
            flags = [t.new() for h in v]
            t.add(*flags)
            for f,h in zip(flags,v):
                for j in h:
                    t.add(-f,*(m[i][j] for i in w))
    return t


if __name__=="__main__":
    for build,counts in ((compatible,(2,3)),(incompatible,(2,3,4))):
        for aa,bb in product(combinations_with_replacement(counts,3),
                             combinations_with_replacement(counts,2)):
            t = build(aa,bb)
            print(t.n,len(t.clauses))
            for c in t.clauses:
                print(*c,0)
