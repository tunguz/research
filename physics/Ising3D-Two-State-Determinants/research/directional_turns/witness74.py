"""Smooth interpolation through t^N for independent directed turn blocks.

Python 3.9+, no packages. Directions are +x,-x,+y,-y,+z,-z.
The multiplier is 1/4, the straight block I and reversal block zero.
"""
from fractions import Fraction
from itertools import product, permutations

N = 74
DIRECTIONS = ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
TURNS = [(u,v) for u,v in product(range(6), repeat=2) if u//2 != v//2]
S_BITS = 15323437
Q_BITS = 11832185
R_BITS = 2752199
PRESSURE = (0, 0, 3, 22, Fraction(375,2), 1980, 24044, 319170,
            Fraction(18059031,4), Fraction(201010408,3),
            Fraction(5162283633,5), 16397040750)


def blocks(s_bits, r_bits):
    s = [[int(i == j) for j in range(6)] for i in range(6)]
    r = [[0] * 6 for _ in range(6)]
    for k, (u,v) in enumerate(TURNS):
        s[u][v] = (s_bits >> k) & 1
        r[u][v] = (r_bits >> k) & 1
    return s, r


def scalar_traces(s, stop):
    """Exact constant terms of tr((DS)^n) through stop."""
    traces = [0] * (stop+1)
    edges = [[v for v in range(6) if row[v]] for row in s]
    for initial in range(6):
        paths = {(0,0,0,initial): 1}
        for n in range(1, stop+1):
            nxt = {}
            for (x,y,z,u), count in paths.items():
                a,b,c = DIRECTIONS[u]
                i,j,k = x+a,y+b,z+c
                if abs(i)+abs(j)+abs(k) > stop-n:
                    continue
                for v in edges[u]:
                    key = (i,j,k,v)
                    nxt[key] = nxt.get(key,0) + count
            paths = nxt
            traces[n] += paths.get((0,0,0,initial),0)
    return traces


def unit(log_derivative):
    """Return integral U with U(0)=1 and t U' / U given."""
    u = [1]
    for n in range(1,len(log_derivative)):
        s = sum(log_derivative[k] * u[n-k] for k in range(1,n+1))
        q,r = divmod(s,n)
        if r:
            raise ArithmeticError("Nonintegral coefficient")
        u.append(int(q))
    return u


def seed(s):
    stop = 2*(N//4)
    t = scalar_traces(s, stop)
    left = unit([-v for v in t])
    right = unit([n*PRESSURE[n//2] if n%2 == 0 else 0 for n in range(stop//2+1)])
    support = [n for n,c in enumerate(left) if c%2]
    if support != [2*n for n,c in enumerate(right) if c%2]:
        raise ArithmeticError("Scalar seed does not give exp(2F) modulo two")
    return t, support


def relation(s,q):
    # Signed permutations of the lattice axes, with optional transposition.
    for p in permutations((0,1,2)):
        for flips in product(range(2),repeat=3):
            perm = [2*p[u//2]+((u%2)^flips[u//2]) for u in range(6)]
            for transpose in (False,True):
                if all(q[perm[u]][perm[v]]==(s[v][u] if transpose else s[u][v])
                       for u,v in TURNS):
                    return perm,transpose
    raise ArithmeticError("Different scalar series")

def jacobian(s, q, r):
    """Rows of the log derivative in F2 at the triangular seed.

    For each displacement maintain the 12 columns of (DT)^k over F2.
    Column j is a bitset of the 12 possible initial states.
    """
    zero = (0,0,0)
    front = {zero: [1<<i for i in range(12)]}
    edges = [(u,*DIRECTIONS[u],[2*v for v in range(6) if s[u][v]],
              [2*v+1 for v in range(6) if q[u][v]],
              [2*v+1 for v in range(6) if r[u][v]]) for u in range(6)]
    rows = []
    for k in range(1,N):
        nxt = {}
        for (x,y,z), cols in front.items():
            for u,a,b,c,diag,diag2,upper in edges:
                i,j,h = x+a,y+b,z+c
                if abs(i)+abs(j)+abs(h) > N-k:
                    continue
                key = i,j,h
                dest = nxt.get(key)
                if dest is None:
                    dest = nxt[key] = [0]*12
                even, odd = cols[2*u], cols[2*u+1]
                for l in diag:
                    dest[l] ^= even
                for l in diag2:
                    dest[l] ^= odd
                for l in upper:
                    dest[l] ^= even
        front = nxt
        if k >= 3 and k%2:
            row = 0
            for j,(u,v) in enumerate(TURNS):
                cols = front[DIRECTIONS[u ^ 1]]
                for a in (0,1):
                    row |= ((cols[2*u+a] >> (2*v)) & 1) << (2*j+a)
            rows.append(row)
    return rows


def rank_witness(rows):
    pivots = {}
    for row in rows:
        while row:
            m = row & -row
            if m not in pivots:
                pivots[m] = row
                break
            row ^= pivots[m]
        if not row:
            raise ArithmeticError("Dependent row")
    return [m.bit_length()-1 for m in pivots]


def verify():
    s,r = blocks(S_BITS,R_BITS)
    t, support = seed(s)
    q,_ = blocks(Q_BITS,0)
    print("Relation:",relation(s,q))
    rows = jacobian(s,q,r)
    pivots = rank_witness(rows)
    if set(pivots) != set(range(37)) - {32} or support != [0,8,24,32]:
        raise ArithmeticError("Unexpected pivot set or seed")
    if len(pivots) != N//2 - 1:
        raise ArithmeticError("Missing row")
    print("Even scalar traces:", *t[2::2])
    print("Common support modulo two:", *support)
    print("Pivot columns (zero-based):", *pivots)
    print("Rank",len(pivots),"for the coefficients from t^4 to t^%d" % N)
    return rows


if __name__ == "__main__":
    verify()

