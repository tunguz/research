"""Integer uniform affine supports for the fifth-ray bound on a closed tilt interval."""
from math import isqrt


SCALE = 16384


def product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def make_table(L, H, R=10000):
    """Return supports uniform on L/R <= beta <= H/R, at integer SCALE.

    For an integer normal n and threshold t, a flag of 1 certifies a
    contradiction by summing the form. A flag of 0 certifies the lower bound
    (c + dx*F_x + dy*F_y + dz*F_z)/SCALE on <g|M|g> - 1/2 for every
    unit Bloch vector F. A flag of -1 makes no assertion.
    """
    if not all(type(i) is int for i in (L,H,R)) or not (0 <= L <= H <= R and R > 0):
        raise ValueError('invalid tilt interval')
    # beta=(L+Hz)/(R+Rz), z>=0. Its rational numerator and denominator
    # below are also positive at the far endpoint, in their leading terms.
    U = (R*R+L*L, 2*(R*R+L*H), R*R+H*H)
    X = (4*R*L, 4*R*(L+H), 4*R*H)
    Z = (2*(R*R-L*L), 4*(R*R-L*H), 2*(R*R-H*H))
    U2 = product(U,U)
    U3 = product(U2,U)
    unavailable = (-1,0,0,0,0)

    def support(nx, ny, nz, t):
        det = nx*nx + ny*ny + nz*nz - t*t
        if det <= 0 or t > nz:
            return unavailable
        A = [2*(nx*x + nz*z) - 16*t*u for x,z,u in zip(X,Z,U)]
        if max(A) >= 0:
            return unavailable
        den = [300*det*u for u in U3]
        A2 = product(A,A)
        AU2 = product(A,U2)
        A2U = product(A2,U)
        # Twice the scalar numerator after subtracting 1/2.
        gap = [16*v + 120*t*a - d for v,a,d in zip(A2U,AU2,den)]
        if min(gap) > 0:
            return (1,0,0,0,0)
        vec = [[SCALE*(60*n*a + b) for a,b in zip(AU2,component)]
               for n,component in zip((nx,ny,nz),(product(A2,X),(0,)*7,product(A2,Z)))]
        center = []
        for row in vec:
            low = min(v//d for v,d in zip(row,den))
            high = max(-(-v//d) for v,d in zip(row,den))
            center.append((low+high)//2)
        lower = []
        for k,d in enumerate(den):
            radius2 = sum((row[k]-m*d)**2 for row,m in zip(vec,center))
            # Exact ceil(sqrt(radius2)), also when radius2 is zero.
            radius = 1+isqrt(radius2-1) if radius2 else 0
            lower.append((SCALE*gap[k]-2*radius)//(2*d))
        return (0,min(lower),*center)

    return support
