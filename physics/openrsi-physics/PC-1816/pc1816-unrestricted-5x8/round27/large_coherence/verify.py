"""Integer large-coherence exclusion for marginals preserving the anchor span."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import isqrt, lcm
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("diagonal_certificate", HERE.parent/"diagonal/verify.py")
diagonal = module_from_spec(spec)
spec.loader.exec_module(diagonal)
require = diagonal.require
# Lower bound on |G_uv|^2/(xy).
E = Fraction(1,5)**2


class BlockMoment(diagonal.Moment):
    def excludes(self, a, b, z, h):
        return self.excludes_squared(a,b,z*z,h)

    def excludes_squared(self, a, b, norm_sq, h):
        upper = a*(self.x+1) + b*(self.y+1)
        if upper >= h*self.d:
            return False
        base, left, right, cross = self.cubic
        trace, coupling = self.cost
        slack = h*h*base + a*a*left + b*b*right + a*b*cross-trace*upper*h-coupling*norm_sq
        c = a*a*self.x + b*b*self.y + a*b*(self.x+self.y-self.d) + norm_sq*self.d
        bound = (E.numerator*self.x*self.y if c >= 0 else
                 E.denominator*(self.x+1)*(self.y+1))
        return E.denominator*slack + bound*c > 0


def plane(x, y, d, n, groups):
    # Uniform lower bound on the critical squared radius, including x=0.
    threshold = (Fraction(x*x, y+1)+E*x)/(d*(1-E))
    P = threshold*Fraction(10**9-1,10**9)
    p,h = P.as_integer_ratio()
    n2 = n*n
    out = []
    for group in range(groups):
        first, past = group*n//groups, (group+1)*n//groups
        for j in reversed(range(first,n)):
            if 4*p*j*j > h*(n2+j*j):
                continue
            for i in range(first,min(j+1,past)):
                rs = (i+1)*(j+1)
                t1, t2 = x*n2-d*rs, x*x*n2-d*d*rs
                if t1 > 0:
                    factor = t1 if t2 >= 0 else (x+1)*n2-d*i*j
                    gap = 4*factor*t2 - (x+1)*(y+1)*d*n2*(i+j+2)**2
                    gain = x*y*n2*(4*x*n2+d*max(0,j-i-1)**2)
                    if E.denominator*gap + E.numerator*gain > 0:
                        continue
                if 4*p >= h and 4*p*j*j >= h*n2:
                    lhs = (2*(i+1)**2+n2)*h-4*p*n2
                    if lhs <= 0 or lhs*lhs*j*j <= n2*(4*p*n2-h*j*j)*(4*p*j*j-h*n2):
                        continue
                break
            else:
                continue
            # This group's upper endpoint and largest surviving upper slope
            # can be used for all pairs in the group in the coupled form.
            out.append((j+1,past))
            break
    return out


def directions(r, s, x, y, d, n):
    # (magnitude of coupling to w, sufficient diagonal for that plane).
    small, large = Fraction(r,n), Fraction(s,n)
    out = [(0,large**2)]
    threshold = (Fraction(x*x,y+1)+E*x)/(d*(1-E))
    P = threshold * Fraction(10**9-1,10**9)
    if P and 4*P*large**2 > 1:
        q = 1/(4*P)
        gap_sq = large**2-q
        scale = 10**8
        gap = Fraction(isqrt(gap_sq.numerator*scale**2//gap_sq.denominator),scale)
        for i in range(1,9):
            z = gap*i/16
            out.append((z,max(q,large**2-2*z*gap)))
    if small < large:
        for i in range(1,9):
            z = (large-small)*i/16
            out.append((z,max(small**2+2*small*z,large**2-2*large*z)))
    return out


def bisectors(left, r, s, q, t, k, l, d, n):
    first = directions(r,s,k,l,d,n)
    second = directions(q,t,l,k,d,n)
    for z,a in first:
        for w,b in second:
            if not a or not b:
                continue
            # Fix first one diagonal entry and then the other, in either order.
            dz = (Fraction(t,n)*z)**2
            dw = (Fraction(s,n)*w)**2
            A, B = a+dw/b, b+dz/a
            for alpha,beta in ((A,b+dz/A),(a+dw/B,B)):
                h = lcm(alpha.denominator,beta.denominator,z.denominator,w.denominator)
                ia, ib, iz, iw = (int(h*v) for v in (alpha,beta,z,w))
                if left.excludes_squared(ia,ib,iz**2+iw**2,h):
                    return True
    return False


def covered(k,l,d,n,groups):
    left = BlockMoment(k,l,d)
    if 4*(k+l+2) <= 3*d or left.excludes(1,1,0,1):
        return True
    if n == 0:
        return False
    right = BlockMoment(l,k,d)
    us, vs = plane(k,l,d,n,groups), plane(l,k,d,n,groups)
    for s,r in us:
        for t,q in vs:
            if left.excludes(s*s,t*t,0,n*n):
                continue
            if left.tilted(r,s,t,n) or right.tilted(q,t,s,n):
                continue
            if bisectors(left,r,s,q,t,k,l,d,n):
                continue
            return False
    return True


def check_identities():
    # G and H can be independently rephased to make their single
    # off-diagonal pairs real. Direct products test the symbolic traces.
    def matmul(a,b):
        return [[sum(v*w for v,w in zip(row,col)) for col in zip(*b)] for row in a]
    def trace(a):
        return sum(a[i][i] for i in range(3))
    for x,y,a,b,z,c in product(range(4),range(4),*(range(3) for _ in range(4))):
        g = [[x,c,0],[c,y,0],[0,0,1]]
        for diagonal_entries, expected in [
            ((-1,0,b), (x-b)*(x*x-b)-x*y*(b+z*z)+c*c*(x+z*z)),
            ((a,b,-1), 1+a*a*x**3+b*b*y**3+(1+x+y)*(a*b*x*y-a*x-b*y)-x*y*z*z
             + c*c*(a*a*x+b*b*y+a*b*(x+y-1)+z*z))
        ]:
            aa,bb,cc = diagonal_entries
            gh = matmul(g,[[aa,0,z],[0,bb,0],[z,0,cc]])
            square = matmul(gh,gh)
            traced = 2*trace(matmul(square,g))+(trace(gh)**2-trace(square))*trace(g)
            require(traced == 2*expected, "block marginal trace identity")


def main():
    check_identities()
    diagonal.check_population_tails()
    for x,y,c in product(range(3),repeat=3):
        # Cayley-Hamilton eliminates all cross terms between both couplings.
        g = [[x,c],[c,y]]
        for i,j in product(range(2),repeat=2):
            residual = sum(g[i][k]*g[k][j] for k in range(2))-(x+y)*g[i][j]
            require(residual == (c*c-x*y if i==j else 0), "anchor-block identity")
    rows = json.loads((HERE/"cells.json").read_text())
    leaves = {}
    for row in rows:
        require(len(row) == 5 and all(type(v) is int for v in row), "five integers")
        k,l,d,n,g = row
        require(0 <= l <= k and d >= 12 and ((n,g) == (0,0) or 1 <= g <= n),
                "population and slope range")
        require((k,l,d) not in leaves, "unique cell")
        leaves[k,l,d] = n,g
    deepest = max(d for k,l,d in leaves)
    stack = [(k,l,12) for k in range(10) for l in range(k+1)]
    while stack:
        k,l,d = stack.pop()
        spec = leaves.pop((k,l,d),None)
        if spec is None:
            require(d < deepest, "incomplete marginal triangle")
            stack.extend((2*k+i,2*l+j,2*d) for i,j in product(range(2),repeat=2)
                         if 2*l+j <= 2*k+i)
        else:
            require(covered(k,l,d,*spec), f"surviving slope region for {(k,l,d)}")
    require(not leaves, "unused cells")
    print(f"PASS {len(rows)} closed population cells, all normalized "
          "anchor-anchor coherences >= 1/5, all slopes and azimuths.")


if __name__ == "__main__":
    main()
