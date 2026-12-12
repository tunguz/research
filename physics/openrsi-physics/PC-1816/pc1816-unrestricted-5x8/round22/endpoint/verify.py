"""Exact arithmetic for the perpendicular-pair marginal and projector exclusions."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import json
from hashlib import sha256
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


def matrix_identities():
    # Polarization checks every coefficient of the homogeneous quadratic identities.
    for n in (2, 3):
        coords = list(product(range(n), repeat=2))
        for a,b in combinations_with_replacement(coords, 2):
            m = [[int((i,j)==a)+int((i,j)==b) for j in range(n)] for i in range(n)]
            tr = sum(m[i][i] for i in range(n))
            m2 = [[sum(m[i][k]*m[k][j] for k in range(n))
                   for j in range(n)] for i in range(n)]
            sigma2 = sum(m[i][i]*m[j][j]-m[i][j]*m[j][i]
                         for i in range(n) for j in range(i))
            if n==2:
                check(all(m2[i][j]-tr*m[i][j]+(i==j)*sigma2 == 0 for i,j in coords),
                      "two-dimensional Cayley-Hamilton")
                continue
            shifted = [[m[i][j]-(i==j)*tr for j in range(n)] for i in range(n)]
            for i,j in coords:
                r,s = (k for k in range(n) if k!=j)
                t,u = (k for k in range(n) if k!=i)
                minor = shifted[r][t]*shifted[s][u]-shifted[r][u]*shifted[s][t]
                check((-1)**(i+j)*minor == m2[i][j]+(i==j)*sigma2,
                      "free-basis cofactor identity")


def planar_bounds():
    k = Q(27, 25)
    check((3-k)*(3-k*k) > 3*k*k and k*k < 3, "condition number gap")
    r = Q(10, 9)
    check((3-r)*(3-r*r) > 3*r and r*r < 3, "diagonal population tilt")
    e = Q(1, 78)
    check((Q(1, 3)+e)/(Q(1, 3)-e) == k, "operator radius")
    rho = Q(1, 20)
    root3_upper = Q(26, 15)
    check(root3_upper**2 > 3, "square root upper bound")
    # The bound applies for 0 <= |a|/x <= rho, x the largest population.
    check((1-root3_upper*rho)*(1-2*root3_upper*rho) > Q(3, 4),
          "coherence cutoff")


def incidence():
    archive = Path(__file__).resolve().parents[2]/"round12/shared_ray_exclusions/aa_sharing_census_r11.json"
    raw = archive.read_bytes()
    check(sha256(raw).hexdigest() == "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095",
          "census digest")
    row, = [r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"] == 3]
    bases = [set(row) for row in row["tris"]]
    u, = bases[0] & bases[1]
    v, = bases[2] & bases[3]
    check(u == 0 and v == 1, "type-3 repeated rays")
    for i,j,k,l in [(0,1,2,3),(2,3,0,1)]:
        s, = bases[i] & bases[j]
        t, = bases[k] & bases[l]
        for a,b,x in product(bases[k]-{t}, bases[l]-{t}, bases[4]):
            check(all({s,a,b,x} & basis for basis in bases), "planar-triple words")


def repeated_fifth():
    delta, e, h = Q(1,20000), Q(1,400), Q(10)
    # In the intermediate Bloch sector, both thresholds have squared sum <=1.
    cut = (1-e)/(1+e)
    check(2*((1-e)**2+(1+e)**2*cut**2) <= 4*h*h*(1-cut**2), "phase arcs")
    threshold = Q(2,327)-Q(2,3)*e
    check((4*h + 2*(1+e+2*h))*delta < threshold, "near-repeat gap")


def fifth_neighbourhood():
    # Uniform norm bounds in the quantitative transfer of the type-39 separators.
    delta, eta = Q(1, 10000), Q(1, 28)
    check(6*delta*15 < Q(1,12), "largest-population separator margin")
    # t^2 <= 1/3, C <= 1+3t, and coupling <= 2t, once x<1.
    # 2(1+t^2)+(1+3t)^2+2(2t)^2 <= 28/3+2 sqrt(3) < 13.
    check((13-Q(28, 3))**2 > 12, "local separator squared norm")
    check(6*delta*13*3*Q(3,2) < eta, "local ratio errors")
    check(6*delta*Q(27,2)*3*Q(8,25) < eta, "population sum error")
    check(18*delta*3 < eta, "final separator error")
    # The remaining population and two tilt variables reduce to closed x,y cells.
    def visit(a,b,c,d,depth):
        if c>b or b+d < Q(32,25)-eta:
            return 1
        lower = min(a*a,(9*a*a-3*b)/4)
        if lower > 3*d/4 + eta:
            return 1

        def ratio_upper(small, other_big):
            # Bound (1-u)/(1+u) via 2(1-u)x^2 <= y+eta.
            if not small:
                return Q(1)
            z = min(Q(1), (other_big+eta)/(2*small*small))
            return z/(2-z)

        if b*ratio_upper(a,d)+d*ratio_upper(c,b)+eta < 1:
            return 1
        check(depth < 28, "population box did not close")
        if depth%2 == 0:
            mid=(a+b)/2
            return visit(a,mid,c,d,depth+1) + visit(mid,b,c,d,depth+1)
        mid=(c+d)/2
        return visit(a,b,c,mid,depth+1) + visit(a,b,mid,d,depth+1)

    leaves = visit(Q(0),Q(1),Q(0),Q(1),0)
    check(leaves == 227, "population leaf count")
    print(f"All-state projector radius 1/10000: {leaves} closed population boxes.")


if __name__ == "__main__":
    incidence()
    matrix_identities()
    planar_bounds()
    fifth_neighbourhood()
    repeated_fifth()
    print("All-state fifth-basis radius 1/20000 near either repeated ray.")
    print("Perpendicular repeated rays: spectral, population and coherence bounds passed.")
