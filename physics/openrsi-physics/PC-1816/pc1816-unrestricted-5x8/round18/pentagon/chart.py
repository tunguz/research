"""Exact chart, tensor Bernstein controls and dual word checks for the pentagon."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, gcd

PAIRS = list(combinations_with_replacement(range(3), 2))
TRIPLES = [(i, (i+1) % 5, 5+i) for i in range(5)]
raysets = {tuple(sorted(set(w))) for w in product(*TRIPLES)}
WORDS = sorted((w for w in raysets if not any(set(v) < set(w) for v in raysets)),
               key=lambda w: (len(w), w))


def cross(x, y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))


def rays(a, b):
    r = [(1,0,0), (0,1,0), (2,0,3*a), None, (0,1-b,b)]
    r[3] = cross(r[2], r[4])
    return r+[cross(r[i],r[(i+1)%5]) for i in range(5)]


# All ray coordinates have degree at most two in each parameter.
# Hence products of coordinates have bidegree at most (4,4).
DEG = 4
DIM = DEG+1


def inverse(m):
    aug = [list(row)+[F(i == j) for j in range(DIM)] for i,row in enumerate(m)]
    for i in range(DIM):
        k = next(k for k in range(i,DIM) if aug[k][i])
        aug[i], aug[k] = aug[k], aug[i]
        pivot = aug[i][i]
        aug[i] = [v/pivot for v in aug[i]]
        for k in range(DIM):
            if k != i:
                h = aug[k][i]
                aug[k] = [x-h*y for x,y in zip(aug[k],aug[i])]
    return [row[DIM:] for row in aug]


def root_controls():
    nodes = [F(k,DEG) for k in range(DIM)]
    mat = [[comb(DEG,j)*t**j*(1-t)**(DEG-j) for j in range(DIM)] for t in nodes]
    inv = inverse(mat)
    data = [[rays(x,y) for y in nodes] for x in nodes]
    out = []
    for label in range(10):
        yy = [[[sum(inv[j][k] * data[i][k][label][u] * data[i][k][label][v]
                    for k in range(DIM)) for u,v in PAIRS] for j in range(DIM)]
              for i in range(DIM)]
        out.append([tuple(sum(inv[i][k]*yy[k][j][h] for k in range(DIM)) for h in range(6))
                    for i,j in product(range(DIM),repeat=2)])
    den = 1
    for block in out:
        for row in block:
            for h in row:
                den = den*h.denominator//gcd(den,h.denominator)
    return [[tuple(int(den*h) for h in row) for row in block] for block in out]


# Both children use the same positive factor 2^DEG after midpoint restriction.
LEFT = [[comb(i,k)*2**(DEG-i) if k<=i else 0 for k in range(DIM)] for i in range(DIM)]
RIGHT = [[comb(DEG-i,k-i)*2**i if k>=i else 0 for k in range(DIM)] for i in range(DIM)]


def transform(block, mat, axis):
    out = []
    for i,j in product(range(DIM),repeat=2):
        row = mat[i if axis==0 else j]
        terms = [(w,block[k*DIM+j if axis==0 else i*DIM+k]) for k,w in enumerate(row) if w]
        out.append(tuple(sum(w*b[h] for w,b in terms) for h in range(6)))
    return out


def subdivide(controls):
    for side_i, m in enumerate((LEFT,RIGHT)):
        along_x = [transform(b,m,0) for b in controls]
        for side_j, n in enumerate((LEFT,RIGHT)):
            yield side_i,side_j,[transform(b,n,1) for b in along_x]


def adj(v):
    a,b,c,d,e,f = v
    return (d*f-e*e, c*e-b*f, b*e-c*d, a*f-c*c, b*c-a*e, a*d-b*b)


def symmetric_coefficients(v):
    return (v[0],2*v[1],2*v[2],v[3],2*v[4],v[5])


def positive_on_box(coef, block):
    a,b,c,d,e,f = coef
    return all(a*x+b*y+c*z+d*u+e*v+f*w>0 for x,y,z,u,v,w in block)


def validate_dual(controls, dual):
    if (len(dual)!=len(WORDS) or any(len(row)!=6 or any(type(v) is not int for v in row)
                                    for row in dual)):
        return False
    a,b,c,d,e,f = [sum(col) for col in zip(*dual)]
    if not (a<0 and a*d-b*b>0 and a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)<0):
        return False
    for word, row in zip(WORDS,dual):
        a,b,c,d,e,f = row
        tr = symmetric_coefficients((d+f,-b,-c,a+f,-e,a+d))
        det = symmetric_coefficients(adj(row))
        for r in word:
            if not (positive_on_box(tr,controls[r]) and positive_on_box(det,controls[r])):
                return False
    return True
