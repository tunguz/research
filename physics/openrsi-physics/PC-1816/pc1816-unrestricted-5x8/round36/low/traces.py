"""Additional exact joint trace tests for the u-plane sphere cover."""
from fractions import Fraction as F
from math import isqrt, sqrt


def traces(caps, *, diag, offdiag, diag2, offdiag2, resolution=16):
    """Generate extra (nx,ny,nz,t) rows when a v-plane cap is known.

    diag and diag2 contain upper uu, upper vv, lower ww for G and G^2.
    offdiag and offdiag2 contain lower and upper real uw, upper |Im uw|,
    upper |vw|, upper |uv| for the corresponding matrix, in one phase gauge.
    Each argument must be an integer or fraction with outward bounds.
    caps are as in supports(), with both local diagonals and radii in hundredths.
    """
    b, v = (F(j, 100) for j in caps[2:])
    if not (0 < b < 1 and v >= 0 and 1 <= resolution <= 100):
        raise ArithmeticError("invalid cap or grid")
    e = v*v/b

    def pack(d, o):
        x, y, w = d
        jl, ju, im, g, c = o
        if not all(type(q) in (int, F) for q in (*d, *o)):
            raise ArithmeticError("rational bounds required")
        if jl > ju or min(im, g, c) < 0:
            raise ArithmeticError("invalid off-diagonal bounds")
        return (w-2*v*g, x*(1+e), y*b, 2*c*v, 2*jl, 2*ju, 2*im)

    exact = pack(diag, offdiag), pack(diag2, offdiag2)
    proposal = tuple(tuple(map(float, item)) for item in exact)
    bf, ef = float(b), float(e)

    def score(data, a, r, x, y, beta, ev):
        eu = r*r/a
        def bound(w, p, q, c, jl, ju, im):
            return w-p*a-q*(1+eu)-c*r-x*(jl if x < 0 else ju)-im*y
        T, S = (bound(*v) for v in data)
        return T > 0 and S > 0 and T*S > 300*(1+eu+ev)*(a+beta-a*beta)

    # The bisection proposes a threshold, and is not used to infer coverage.
    # Recheck each integer form independently before exporting it.
    K = resolution
    N = 10000*K
    out = []
    for i in range(-K, K+1):
        for j in range(K+1):
            length = sqrt(i*i+j*j)
            def candidate(t):
                p = 1/(K*(1+t))
                return score(proposal, (1-t)/(1+t), length*p, i*p, j*p, bf, ef)
            for step in range(25):
                upper = step/25
                if candidate(upper):
                    break
            else:
                continue
            lower = max(0, upper-0.04)
            for _ in range(12):
                mid = (upper+lower)/2
                if candidate(mid):
                    upper = mid
                else:
                    lower = mid
            t = int(upper*N)+2
            nx, ny = i*10000, j*10000
            if not 0 <= t < N:
                continue
            a = F(N-t, N+t)
            x, y = F(nx, N+t), F(ny, N+t)
            r = F(isqrt((nx*nx+ny*ny)*10**12)+1, (N+t)*10**6)
            if score(exact, a, r, x, y, b, e):
                out.append((nx, ny, -N, t))
                if ny:
                    out.append((nx, -ny, -N, t))
    return out
