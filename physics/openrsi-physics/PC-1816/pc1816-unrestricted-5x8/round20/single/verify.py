"""Integer interval replay for three real bases in an order-three orbit."""
import json
from math import isqrt
from pathlib import Path

SCALE = 1 << 26
ROOT3 = isqrt(3 * SCALE**2)
INDICES = ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))


def product(a, b):
    products = [x*y for x in a for y in b]
    return (min(products)//SCALE, -(-max(products)//SCALE))


def positive_ratio(a, b):
    return (a[0]*SCALE//b[1], -(-a[1]*SCALE//b[0]))


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def minus(a):
    return (-a[1], -a[0])


def scaled(a, c):
    return (a[0]*c, a[1]*c)


def outer(ray):
    return [scaled(product(ray[i], ray[j]), 1 if i==j else 2) for i,j in INDICES]


def is_outside(s, t):
    # Positive ordered coordinates r_0 >= r_1 >= r_2.
    return t[0]>s[1] or s[0]**2+t[0]**2+2*s[0]*SCALE>SCALE**2


def basis_ranges(s, t):
    h = add(product(s,s), product(t,t))
    den = add((SCALE,SCALE), h)
    r = [positive_ratio(n,den) for n in (add((SCALE,SCALE),minus(h)), scaled(s,2), scaled(t,2))]
    rot = []
    for i in range(3):
        row = []
        for j in range(3):
            a = scaled(product(r[i],r[j]),3)
            if i==j:
                a = add(a,(-SCALE,-SCALE))
            else:
                b = product((ROOT3,ROOT3+1),r[3-i-j])
                a = add(a,minus(b) if (j-i)%3==1 else b)
            row.append((a[0]//2,-(-a[1]//2)))
        rot.append(row)
    return outer(r), list(map(outer,zip(*rot))), list(map(outer,rot))


def lower(coeffs, ranges):
    return sum(c*(l if c>=0 else u) for c,(l,u) in zip(coeffs,ranges))


def form(h):
    a,b,c,d,e,f=h
    k = (d*f-e*e,c*e-b*f,b*e-c*d,a*f-c*c,b*c-a*e,a*d-b*b)
    diag = (a,d,f)
    trace = a+d+f
    if not any(k[i]>0 and trace-q>0 for i,q in zip((0,3,5),diag)):
        raise ValueError("Every witness needs a positive coordinate-plane compression")
    diameter = 2*max(abs(a)+abs(b)+abs(c),abs(b)+abs(d)+abs(e),abs(c)+abs(e)+abs(f))
    return h,k,trace,diameter


def valid(witness, fields):
    h,k,trace,diameter = witness
    axis,forward,inverse=fields
    # At g=3/10 the rotational mean is (7 I - P_r)/20.
    if 5000*(lower(h,axis)-7*trace*SCALE)<=20*diameter*SCALE:
        return False
    return lower(k,axis)>0 and all(any(lower(k,v)>0 for v in basis) for basis in (forward,inverse))


def quarters(s,t):
    m=(s[0]+s[1])//2
    n=(t[0]+t[1])//2
    return [(a,b) for a in ((s[0],m),(m,s[1])) for b in ((t[0],n),(n,t[1]))]


def main():
    from collections import Counter
    data=json.loads(Path(__file__).with_name("cells.json").read_text())
    pool=[form(h) for h in data["forms"]]
    tree=iter(data["tree"])
    counts=Counter()
    def visit(s,t,depth):
        if depth>20:
            raise ValueError("Invalid subdivision")
        code=next(tree)
        if code==-2:
            if not is_outside(s,t):
                raise ValueError("Incorrect domain pruning")
            counts["outside"]+=1
        elif code==-1:
            for a,b in quarters(s,t):
                visit(a,b,depth+1)
        elif 0<=code<len(pool):
            if not valid(pool[code],basis_ranges(s,t)):
                raise ValueError(("Invalid certificate",s,t,code))
            counts["certified"]+=1
        else:
            raise ValueError("Invalid subdivision code")
    visit((0,SCALE//2),(0,SCALE//2),0)
    if next(tree,None) is not None:
        raise ValueError("Surplus cells")
    print(f"Order-three real orbit: {len(pool)} forms, {counts['certified']} certified cells "
          f"and {counts['outside']} outside cells. All viable marginals require r*G r < 3/10 "
          f"through closed projector distance 1/5000.")


if __name__=="__main__":
    main()
