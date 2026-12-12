"""Check the witness identities on noncommuting complex Hermitians with integer arithmetic."""
from itertools import product


# A Gaussian integer is a pair. Python complex uses floating point.
def plus(a, b):
    return (a[0]+b[0], a[1]+b[1])


def times(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def conj(a):
    return (a[0], -a[1])


def dot(x, y):
    r = (0, 0)
    for a, b in zip(x, y):
        r = plus(r, times(a, b))
    return r


def mm(A, B):
    return [[dot(row, col) for col in zip(*B)] for row in A]


def trace(A):
    result = dot([A[i][i] for i in range(3)], [(1,0)]*3)
    if result[1]:
        raise ArithmeticError('nonreal trace')
    return result[0]


def norm(a):
    return a[0]**2+a[1]**2


def main():
    cases = 0
    for c, d, e, t in product(((0,0), (1,2), (-2,5)), ((1,-1), (0,0)),
                               ((-1,3), (2,0)), (0,1,2,3,4)):
        a, b, w = 6, 8, 9
        p, total = a+b, a+b+w
        Q = norm(d)+norm(e)
        A = a*b-norm(c)
        F = b*norm(d)+a*norm(e)-2*times(conj(d), times(c, e))[0]
        G = [[(a,0), c, d], [conj(c), (b,0), e], [conj(d), conj(e), (w,0)]]
        du, dv = times((-t,0),d), times((-t,0),e)
        H = [[(1,0), (0,0), du], [(0,0), (1,0), dv],
             [conj(du), conj(dv), (-1+t*t*Q,0)]]
        GH = mm(G,H)
        T, S = trace(GH), trace(mm(G,GH))
        if T != p-w-(2*t-w*t*t)*Q or S != (
                p*p-w*w-2*A-2*t*(total*Q-F)+t*t*Q*(w*w+Q)):
            raise ArithmeticError('trace expansion')
        twice_sigma = T*T-trace(mm(GH,GH))
        lhs = 2*trace(mm(G,mm(GH,GH)))+total*twice_sigma
        rhs = 2*(T*S + (w*A-F)*(-1+t*t*Q))
        if lhs != rhs:
            raise ArithmeticError('adjugate identity')
        cases += 1
    print(f'PASS integer matrix identity checks on {cases} Hermitian examples')


if __name__ == '__main__':
    main()
