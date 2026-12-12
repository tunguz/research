"""Exact coefficient and scalar checks for PROOF.md."""
from fractions import Fraction as F


def cubic(x):
    return -89*x**3 + 242*x*x - 193*x + 48


def derivative(x):
    return -267*x*x + 484*x - 193


def balanced(x):
    w = (1-x)/2
    c = (1-x*x-2*w*w)/2
    return x*(x+x*x-c), 2*w*(w+w*w-c)


# Identity of polynomials of degree at most three by four evaluations.
for x in map(F, range(4)):
    first, rest = balanced(x)
    assert first == x*(7*x*x+2*x-1)/4
    assert rest == -(1-x)**2*(2*x-1)/2
    assert cubic(x) == 4*(first+24*rest)

bounds = []
for i in range(8, 16):
    lo, hi = F(i,16), F(i+1,16)
    step = (hi-lo)/3
    bounds.extend([cubic(lo), cubic(lo)+step*derivative(lo),
                   cubic(hi)-step*derivative(hi), cubic(hi)])
assert min(bounds)>0
assert balanced(F(1,2))[0] == F(7,32)
assert (1-F(1,4)-2*F(1,16))/2 == F(5,16)
assert F(5,16)**2/4 == F(25,1024) < F(7,32)/8
assert (F(23,24)-F(1,8))/F(7,8) == F(20,21)
a, b = F(2,5), F(5,4)
k = a*(b-1)/(b-a)
assert k == F(2,17) and 2/(2+k) == F(17,18) < F(20,21)
assert 4*(1-a)-2*a*b+(2-b)**2/2-b*b == F(19,160) > 0
assert 8*(1-a)-2*a*b > 0 and a<1
for s in range(1,5):
    assert (8*s+2*s-1+1)//2 == 5*s
print("PASS repetition bound, minimum Bernstein coefficient", min(bounds))
print("PASS shared cap and five representatives per input")
