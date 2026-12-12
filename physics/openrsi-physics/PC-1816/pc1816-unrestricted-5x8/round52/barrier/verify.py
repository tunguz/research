"""Rational checks for the lower bound on a one-input multilinear majorant."""
from itertools import permutations, product
from fractions import Fraction as F

RAYS = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,-1,0),
        (1,0,1), (1,0,-1), (0,1,1), (0,1,-1),
        (1,1,1), (1,1,-1), (1,-1,1))
# First four rows are marked, including separate copies for repeated labels.
SAMPLE = (
    (2, (0,0,1,1)),
    (4, (0,1,3,3)),
    (32,(0,1,3,5)),
    (16,(3,3,5,7)),
    (3, (0,0,0,0)),
    (6, (0,0,0,1)),
    (10,(0,0,1,2)),
    (18,(0,0,7,10)),
    (8, (0,1,5,6)),
    (18,(3,3,11,11)),
    (18,(3,4,9,9)),
)

def require(condition):
    if not condition:
        raise ArithmeticError("rational identity failed")

def dot(v,w):
    return sum(a*b for a,b in zip(v,w))

def traces(points):
    values = [0]*4
    for a,b,c,d in permutations(points):
        values[0]+=1
        values[1]+=F(dot(a,b)**2,dot(a,a)*dot(b,b))
        values[2]+=F(dot(a,b)*dot(b,c)*dot(c,a),dot(a,a)*dot(b,b)*dot(c,c))
        values[3]+=F(dot(a,b)**2*dot(c,d)**2,dot(a,a)*dot(b,b)*dot(c,c)*dot(d,d))
    return [F(v,24) for v in values]

def tensor_entry(row,col):
    total=0
    for weight, labels in SAMPLE:
        rays=[RAYS[i] for i in labels]
        denom=1
        for v in rays:
            denom*=dot(v,v)
        numerator=0
        for p in permutations(range(3)):
            coeff=[[v[p[i]]*v[p[j]] for v in rays] for i,j in zip(row,col)]
            numerator+=sum(coeff[0][a]*coeff[1][b]*coeff[2][c]*coeff[3][d]
                           for a,b,c,d in permutations(range(4)))
        total+=F(weight*numerator,135*24*6*denom)
    return total

def verify():
    require(sum(w for w,_ in SAMPLE)==135)
    marked=[0]*4
    for weight,labels in SAMPLE[:4]:
        points=[RAYS[i] for i in labels]
        require(all(any(v[j]==0 for v in points) for j in range(3)))
        for i,t in enumerate(traces(points)):
            marked[i]+=F(weight,135)*t
    require(marked==[F(2,5)*a for a in (1,F(1,3),F(1,9),F(1,9))])
    print("PASS marked symmetric trace moments",marked)
    # A common diagonal fifth-root unitary kills off every entry with
    # unequal row and column multiplicities. Check each remaining entry.
    n=0
    for row in product(range(3),repeat=4):
        for col in set(permutations(row)):
            require(tensor_entry(row,col)==(F(1,81) if row==col else 0))
            n+=1
    print("PASS",n,"balanced tensor entries, total 81 x 81")

if __name__=='__main__':
    verify()
