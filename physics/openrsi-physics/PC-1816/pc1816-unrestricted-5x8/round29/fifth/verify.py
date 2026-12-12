"""Check the phase geometry and exact constants of the excluded fifth plane."""
from fractions import Fraction as F
from itertools import product

def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def phase_checks():
    # In the (v,w) qubit, J has off-diagonal z+i t. The two mate
    # expectations are opposite and have a nonzero sinusoidal amplitude
    # for a noncoordinate qubit ray. Check the quadratic identity on a
    # degree-sufficient grid (each input has degree at most two).
    for a,b,c,d in product(range(3), repeat=4):
        real, imag = a*c+b*d, a*d-b*c
        require(real**2+imag**2 == (a*a+b*b)*(c*c+d*d), 'qubit phase identity')
    for A, x, y, l, k, m in product(range(3), repeat=6):
        disk = A*(x*x+y*y)+2*(l*x+k*y)-m
        shifted = (A*x+l)**2+(A*y+k)**2-(l*l+k*k+A*m)
        require(A*disk == shifted, 'complex disk completion')


def constants():
    # For the allowed opposite phase take f=(1,-t)/sqrt(1+t²).
    # Check all three independent entries of the claimed cone expansion.
    for a, d, h, t in product(range(3), range(3), range(3), map(F,(1,2,3))):
        I = a-h*t
        w = d-a+h*(t-1/t)
        mate = h*(t+1/t)/(1+t*t)
        require(I+mate*t*t == a and I+w+mate == d and mate*t == h,
                'qubit cone expansion')
    require(F(59,100)/236 == F(1,400), 'hemisphere transfer radius')
    U = F(1,1000)**2
    V, W = F(1,236)**2-U, F(1,140)**2-U
    total = 1-U
    require(min(V, W)>0 and V+W < total, 'nonempty interval')
    require(min(V*(total-V), W*(total-W)) > F(1,250)**2, 'product lower bound')
    half_width = (1000+F(1,1000))/2
    require(F(101,1000) < (2*F(4,25))**2, 'coherence envelope')
    require((1-F(1,10))**2/(4*F(1,10)) == F(81,40), 'determinant envelope')
    require((1-F(6,19))/2 > F(1,3), 'perpendicular population')
    margin = F(1,750)-F(4,25000)-F(81,40)*half_width*U
    require(margin>0, 'strict distance')
    print(f'PASS fifth support avoids the clean plane by 1/1000; margin {margin}')


if __name__ == '__main__':
    phase_checks()
    constants()
