"""Dimension-free forbidden-probability certificates. Standard library only."""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def indices(profile):
    out = []
    j = 0
    for n in profile:
        out.append(range(j, j+n))
        j += n
    return out


@lru_cache(None)
def forms(A, B):
    """Each term (i,j,c) denotes c*M_ij. Store one copy, M symmetric."""
    slots = []
    eq = [((0,0,1),)]
    d = 1
    for size in A + B:
        current = [[(i,1)] for i in range(d,d+size-1)]
        current.append([(0,1)] + [(i,-1) for i in range(d,d+size-1)])
        slots.extend(current)
        d += size-1
        for a,b in combinations(current,2):
            eq.append(tuple((i,j,u*v) for i,u in a for j,v in b))
    cross = [tuple((i,j,u*v) for i,u in a for j,v in b)
             for a,b in product(slots[:sum(A)], slots[sum(A):])]
    return d, eq, cross


def positive(M):
    """Leading principal minors by symmetric fraction-free elimination."""
    prev = 1
    for k in range(len(M)):
        pivot = M[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1,len(M)):
            for j in range(i,len(M)):
                value = pivot*M[i][j] - M[k][i]*M[k][j]
                M[i][j], rem = divmod(value, prev)
                require(rem == 0, "nonintegral pivot")
        prev = pivot
    return True


def matrix(A, B, zeros, den, y, z, shift):
    d, eq, cross = forms(tuple(A), tuple(B))
    require(len(y)==len(eq) and len(z)==len(cross), "invalid dual shape")
    require(all(type(v) is int for v in y+z+[den,shift]), "noninteger multiplier")
    require(den>0 and min(z)>=0 and shift>=0, "invalid sign")
    M = [[0]*d for i in range(d)]
    for k in range(d):
        M[k][k] = 2*shift
    def add(terms, scale):
        for i,j,c in terms:
            M[i][j] += scale*c
            M[j][i] += scale*c
    for r,v in zip(eq,y):
        add(r,v)
    for k,r in enumerate(cross):
        add(r, (den if k in zeros else 0) - z[k])
    return M


def verify(A, B, zeros, record):
    den, y, z, shift = record
    require(positive(matrix(A,B,zeros,den,y,z,shift)), "nonpositive certificate")
    bound = Fraction(-y[0]-(1+len(A)+len(B))*shift, den)
    require(bound > 0, "nonpositive lower bound")
    return bound


def forbidden(mask):
    return {i for i,v in enumerate("".join(mask["rows"])) if v == "0"}


def basis(profile):
    slots = []
    offset = 1
    for size in profile:
        v = [[(offset+i,1)] for i in range(size-1)]
        offset += size-1
        # Use a common first vector followed by one fewer vector per input.
        slots.extend(v+ [[(0,1)] + [(u[0][0],-1) for u in v]])
    return slots


def conditional_layout(A,B,zeros,side):
    require(side in ("A","B"), "bad side")
    if side=="B":
        zeros = {(k%sum(B))*sum(A)+(k//sum(B)) for k in zeros}
        A,B = B,A
    S = basis(A)
    size = 1 + sum(A)-len(A)
    pairs = [(S[i],S[j]) for block in indices(A) for i,j in combinations(block,2)]
    tri = [(i,j) for i in range(size) for j in range(i,size)]
    return A,B,S,size,pairs,tri,zeros


def blocks(A,B,zeros,side,den,norm,common,orth,shift):
    A,B,S,size,pairs,tri,Z = conditional_layout(A,B,zeros,side)
    require(len(common)==len(B)-1 and all(len(c)==len(tri) for c in common), "bad common")
    require(len(orth)==sum(B) and all(len(h)==len(pairs) for h in orth), "bad orth")
    require(all(type(t) is int for row in common+orth+[[den,norm,shift]] for t in row),
            "nonintegral conditional certificate")
    require(den>0 and shift>=0,"invalid sign")
    base = [-sum(col) for col in zip(*common)] if common else [0]*len(tri)
    base[0] += norm
    for group, row in zip(indices(B),[base]+common):
        for j in group:
            M = [[0]*size for _ in range(size)]
            for (u,v),value in zip(tri,row):
                M[u][v] = M[v][u] = 2*value
            for u in range(size):
                M[u][u] += 2*shift
            for (a,b),h in zip(pairs,orth[j]):
                for i,x in a:
                    for k,y in b:
                        M[i][k] += h*x*y
                        M[k][i] += h*x*y
            for i,coeffs in enumerate(S):
                if i*sum(B)+j in Z:
                    for k,x in coeffs:
                        M[k][0] += den*x
                        M[0][k] += den*x
            yield M


def verify_conditional(A,B,zeros,record):
    side,den,norm,common,orth,shift = record
    for M in blocks(A,B,zeros,*record):
        require(positive(M), "invalid conditional block")
    a,b = (A,B) if side=="A" else (B,A)
    floor = Fraction(-norm-(1+len(a))*len(b)*shift,den)
    require(floor>0, "nonpositive conditional loss bound")
    return floor

