"""Small exact transport inverses and uniform analytic tail estimates."""
from fractions import Fraction as Q
from gaps import MU, need

U = Q(128,129)
R = Q(5,4)
ROOT2 = Q(99,70)  # strict upper
THETA = 1-Q(1,1<<36)


def k1(scale):
    q = 1/(R*scale)
    return 4*q/(1-q*q)


def k2(scale):
    return ROOT2/(MU*(1-1/(R*scale)))


def unit_line(m, N, h, q):
    """Direct inversion of the original suffix operator, no row differencing."""
    c = (1 if N == 0 else 2)
    w = Q(m,2)
    values = []
    norm = Q(0)
    for n in range(N,-1,-h):
        a = MU*(n+1)
        p = int(n==N)-2*MU*sum(k*x for k,x,y in values)
        r = -2*MU*sum(k*y for k,x,y in values)
        x = (a*p+w*r)/(a*a+w*w)
        y = (a*r-w*p)/(a*a+w*w)
        need(a*x-w*y == p and w*x+a*y == r,'transport substitution')
        norm += (1 if n==0 else 2)*q**(N-n)*(abs(x)+abs(y))/c
        values.append((n,x,y))
    return norm


def estimates():
    need(ROOT2*ROOT2>2 and 0<MU<Q(1,2), 'analytic constants')
    q = 1/(R*U)
    need(0<q<1, 'decreasing weights')
    result = {}
    fields = []
    for h, parity in [(2,0),(1,0),(1,1)]:
        r = q**h
        # m>=8 or N>=16, independent of the other index.
        time = ROOT2*(1+r)/(4*(1-r))
        radial = ROOT2/MU*(Q(1,17)+Q(32,17*(17-h))*r/(1-r))
        prices = [(unit_line(m,n,h,q),m,n) for m in range(parity,8,2)
                  for n in range(h-1,16,h)]
        j,m,n = max(prices)
        need(max(time,radial)<j<=1/MU, 'transport cutoff')
        fields.append(j)
        result[f'stride_{h}_parity_{parity}'] = dict(
            finite_columns=len(prices), peak=[m,n], maximum=str(j),
            time_tail=str(time), radial_tail=str(radial))
    need(max(fields)==1/MU, 'exact transport norm')
    return (fields[0],fields[1],fields[1],fields[2]),result
