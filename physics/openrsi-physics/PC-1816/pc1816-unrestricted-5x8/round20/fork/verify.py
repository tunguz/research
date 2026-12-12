"""Exact torus cover for the type-2 fork with two flat free bases."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path

# Signed intervals use integer endpoints in units of 1/Q. Trigonometry
# enters only through the rational parametrization of the unit circle.
Q = 1 << 22
ONE = (Q, Q)
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def scale(a, n):
    return (n*a[0], n*a[1]) if n >= 0 else (n*a[1], n*a[0])


def product_interval(a, b):
    ends = [x*y for x in a for y in b]
    return min(ends)//Q, -((-max(ends))//Q)


def rational(value):
    n = value.numerator*Q
    d = value.denominator
    return n//d, -((-n)//d)


def complex_product(a, b):
    x,y = a
    u,v = b
    return (add(product_interval(x,u), neg(product_interval(y,v))),
            add(product_interval(x,v), product_interval(y,u)))


def conjugate(a):
    return a[0], neg(a[1])


def arc(t):
    """Range of (1-t^2+2it)/(1+t^2), for t confined to [-1,1]."""
    a,b = (Fraction(v,Q) for v in t)
    cos = lambda x: (1-x*x)/(1+x*x)
    sin = lambda x: 2*x/(1+x*x)
    high_cos = 1 if a <= 0 <= b else max(cos(a),cos(b))
    return ((rational(min(cos(a),cos(b)))[0], rational(high_cos)[1]),
            (rational(sin(a))[0], rational(sin(b))[1]))


rad = isqrt(3*Q*Q//4)
omega = ((-Q//2,-Q//2),(rad,rad+1))
powers = ((ONE,ZERO),omega,conjugate(omega))


@lru_cache(maxsize=None)
def chart(t):
    a = arc(t)
    a2 = complex_product(a,a)
    values = [complex_product(a2,powers[-k])[0] for k in range(3)]
    # The diagonal copositivity expression is concave in X.
    margins = [min(12*Q + 12*z + ((-11*z*z)//Q) for z in x) for x in values]
    return a,a2,values,margins


def covers(a, b, t):
    u,u2,x,dx = chart(a)
    v,v2,y,dy = chart(b)
    h = complex_product(v,conjugate(u))
    h2 = complex_product(v2,conjugate(u2))
    z = [add(complex_product(h2,powers[-s])[0],
             scale(product_interval(t,complex_product(h,powers[s])[0]),2))
         for s in range(3)]
    for k,l in product(range(3), repeat=2):
        if min(dx[k],dy[l]) < 0:
            continue
        # Mixed form is bilinear in X,Y, affine in Z, with positive Z slope.
        raw = min((8*z[(l-k)%3][0] - 12*Q + 6*(i+j))*Q - 11*i*j
                  for i,j in product(x[k],y[l]))
        off = raw//Q
        if off >= 0 or dx[k]*dy[l] >= off*off:
            return True
    return False


def bisect(t):
    lo,hi = t
    mid = (lo+hi)//2
    return (lo,mid),(mid,hi)


def partition(a,b,t,depth,counts):
    if covers(a,b,t):
        counts[depth] = counts.get(depth,0)+1
        return
    if depth >= 8:
        raise ValueError(f"Unresolved chart box {(a,b,t)}")
    for i,j,k in product(bisect(a),bisect(b),bisect(t)):
        partition(i,j,k,depth+1,counts)


def main():
    data = Path(__file__).resolve().parents[2]/"round12/shared_ray_exclusions/aa_sharing_census_r11.json"
    raw = data.read_bytes()
    assert sha256(raw).hexdigest()=="8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
    row = next(r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"]==2)
    assert row["fam"]==[[0,1],[0,2]] and row["total"]==741402
    assert (2-Fraction(9,32))**2 < 3  # tan(pi/12)=2-sqrt(3)
    assert 4*rad**2 < 3*Q**2 < 4*(rad+1)**2
    assert Fraction(3,144)*Fraction(23,6) < Fraction(1,12)
    angular = (-9*Q//32, 9*Q//32)
    counts = {}
    partition(angular,angular,(-Q,Q),0,counts)
    assert sum(Fraction(number,8**d) for d,number in counts.items()) == 1
    print("Type 2, two independent flat free bases: exact phase cover", sorted(counts.items()))
    print("The selected word has norm cost <=11/12. Certified joint marginal/projector bound 1/144.")


if __name__ == "__main__":
    main()
