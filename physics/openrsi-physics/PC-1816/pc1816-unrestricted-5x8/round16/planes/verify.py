"""Check the incidence reduction, rational identities and lifting examples of PROOF.md."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
PRIOR = {"5x8": {9, 10, 14, 15, 16, 17, 18}, "6x7": {23, 25, 26, 38, 40, 42, 43, 44, 45, 46}}
FORCED = {"5x8": [11, 12], "6x7": [27, 30, 31, 32, 33, 39, 41]}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "wrong input census")
    for shape, data in json.loads(raw)["shapes"].items():
        m = data["m"]
        residual = []
        planes = []
        all_state = []
        at_identity = []
        stars = []
        for row in data["hypergraphs"]:
            rays_in_basis = [[] for _ in range(m)]
            for ray, incident in enumerate(row["fam"]):
                for basis in incident:
                    rays_in_basis[basis].append(ray)
            next_ray = len(row["fam"])
            for basis in rays_in_basis:
                while len(basis) < 3:
                    basis.append(next_ray)
                    next_ray += 1
            check(rays_in_basis == row["tris"], "inconsistent basis labels")
            bases = list(map(set, rays_in_basis))
            check(all(len(x & y) <= 1 for x,y in combinations(bases,2)), "two shared rays")
            label = row["ha_idx"]
            degree = Counter(r for basis in bases for r in basis)
            if max(degree.values()) >= m-1:
                stars.append(label)
            if not row["k_AA"] or label in PRIOR[shape]:
                continue
            residual.append(label)
            for ray in degree:
                neighbours = set.union(*(basis for basis in bases if ray in basis)) - {ray}
                if all(basis & neighbours for basis in bases):
                    planes.append(label)
                    break
            for central in bases:
                if all(central & basis for basis in bases):
                    profile = sorted(degree[ray]-1 for ray in central)
                    certificate = [label, row["total"]]
                    if profile in ([1,1,2], [1,1,3]):
                        all_state.append(certificate)
                        at_identity.append(certificate)
                    elif profile == [1,2,2]:
                        at_identity.append(certificate)
                    else:
                        raise ValueError(f"unexpected central-basis profile {profile}")
                    break
        check(planes == FORCED[shape], "forced planes")
        expected = [[12,113324]] if m == 5 else [[33,76388], [39,141107]]
        check(at_identity == expected and all_state == expected[:1], "theorem applications")
        check(stars == ([10,16,18] if m == 5 else [26,44,46]), "high-degree types")
        check(len(residual)-len(at_identity) == (11 if m == 5 else 37), "remaining count")
        print(f"{shape}: forced-plane types {planes}; all-state exclusions {all_state}; "
              f"maximal-state exclusions {at_identity}; high-degree upgrades {stars}.")


def det(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
            - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
            + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))


def neg_adj(m):
    # (-adj m)[i,j] is the negative cofactor formed by deleting row j, column i.
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            minor = [[m[h][k] for k in range(3) if k != i] for h in range(3) if h != j]
            row.append((-1)**(i+j+1)*(minor[0][0]*minor[1][1]-minor[0][1]*minor[1][0]))
        out.append(row)
    return out


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def apply(m,v):
    return [dot(row,v) for row in m]


def lift_example():
    # Two perpendicular-line generators in W, with nonzero cross block.
    lines = [[1,0], [F(3,5),F(4,5)]]
    weights = [F(2,5), F(1,3)]
    beta = [F(1,4), -F(2,3)]
    residual = F(1,7)
    for count in (0,1,2):
        lifted = [u+[dot(beta,u)] for u in lines[:count]]
        g = [[sum(w*v[i]*v[j] for w,v in zip(weights,lifted)) for j in range(3)]
             for i in range(3)]
        g[2][2] += residual
        a = [row[:2] for row in g[:2]]
        b = apply(a,beta)
        check(b == [g[0][2],g[1][2]] and g[2][2] == dot(b,beta)+residual, "lift blocks")
        check(all(dot([-u[1],u[0],0],v)==0 for u,v in zip(lines,lifted)), "word nullspace")
        if count == 2:
            check(det(g)>0 and any(b), "full-rank lifting example")
        if count == 1:
            check(det(g)==0 and any(b), "singular lifting example")


def complex_plane_controls():
    # Matrices are real in this choice of phases, but the bases have genuinely
    # complex rotations. Represent a complex vector as two rational columns.
    def vector(j, x=1, y=0, k=None, u=0, v=0):
        re, im = [0]*3, [0]*3
        re[j], im[j] = x,y
        if k is not None:
            re[k], im[k] = u,v
        return re, im

    def basis(axis, u, v):
        j,k = sorted({0,1,2}-{axis})
        return [vector(axis), vector(j, 1, 0, k, u, v), vector(j, -u, v, k, 1, 0)]

    def inner(m, x, y):
        ax,ay = x
        bx,by = (apply(m,z) for z in y)
        return dot(ax,bx)+dot(ay,by), dot(ax,by)-dot(ay,bx)

    bases = [[vector(i) for i in range(3)], basis(0,2,1), basis(1,F(1,2),0),
             basis(2,1,0), basis(2,F(1,2),F(1,2)), basis(2,0,2)]
    identity = [[int(i==j) for j in range(3)] for i in range(3)]
    for t, pa,pb,pc in ((F(1,3),F(2,5),F(2,5),F(1,5)),
                         (F(1,3),F(1,2),F(3,8),F(1,8))):
        d,s = F(3,5),F(4,5)
        A,B = d-t,-d-t
        T = pa*B+pb*A
        C = A-2*T/pb
        K = [[A,s,(C-A)/2],[s,B,0],[(C-A)/2,0,-C]]
        H = neg_adj(K)
        check(sum(p*H[i][i] for i,p in enumerate((pa,pb,pc)))<0, "control marginal sign")
        for rays in bases:
            check(all(inner(identity,v,w)==(0,0) for v,w in combinations(rays,2)), "basis control")
            j = next(index for index,ray in enumerate(rays) if inner(K,ray,ray)[0]>=0)
            v,w = [ray for index,ray in enumerate(rays) if index!=j]
            a,b = inner(H,v,v)[0],inner(H,w,w)[0]
            x,y = inner(H,v,w)
            check(min(a,b)>=0 and a*b>=x*x+y*y, "direct complex compression failed")


def scalars():
    check(14**2 > 2*9**2, "four-zone width")
    t = F(1,3)
    check(4*t*t == (1-t*t)/2, "types 12 and 33 threshold")
    t = F(9,20)
    check(t < F(1,2) and 4*t*t > 1-t*t, "type 39 first threshold")

    # Polynomial identities, on Cartesian interpolation grids with at least
    # three values in each variable (degree at most two in each). Denominators
    # in the formulas below are nonzero on this grid.
    for d,t,r in product((F(1,5),F(2,5),F(3,5)),(F(1,4),F(1,3),F(1,2)),(F(1),F(5,4),F(2))):
        L = (1+r)*t - (r-1)*d
        A = d-t
        check(r*A+L == d+t, "trace bound factorization")
    for A,C,z in product((F(1),F(3),F(5)),(F(2),F(4),F(6)),(F(1,4),F(2,3),F(1))):
        check(A-C*z*z+(C-A)*z == (1-z)*(A+C*z), "selected single-basis ray")
    for r in (F(1),F(4,3),F(2)):
        t = F(1,2)
        def threshold(d):
            return (d+t)*((1+r)*t-(r-1)*d)/(r*(1-t*t))
        check(threshold(t)==4/(3*r) and threshold(1)==3/r-1, "concave endpoint bound")
    for d,s in ((F(3,5),F(4,5)), (F(4,5),F(3,5)), (F(5,13),F(12,13))):
        for t in (F(1,3),F(1,4)):
            A,B = d-t,-d-t
            for pa,pb,pc in ((F(2,5),F(2,5),F(1,5)), (F(1,2),F(3,8),F(1,8))):
                T = pa*B+pb*A
                C = A-2*T/pb
                K = [[A,s,(C-A)/2],[s,B,0],[(C-A)/2,0,-C]]
                H = neg_adj(K)
                trace = dot([pa,pb,pc],[H[i][i] for i in range(3)])
                check(det(K)>0 and A>0 and B<0 and C>0, "witness signature")
                check(trace==A*T-T*T/pb+pc*(1-t*t), "adjugate trace")
                if t == F(1,3):
                    check(trace<0, "all-state threshold sample")
                for i,row in enumerate(apply(neg_adj(H), [1,2,3])):
                    check(row==-det(K)*apply(K,[1,2,3])[i], "adjugate identity")
    # The upper-bound word proof has arbitrary positive B,D in the denominator.
    for B,D,z,v in product((F(1),F(2)),(F(2),F(3)),(F(1,2),F(1)),(F(1,3),F(1))):
        K = [[0,B*z/2,D*v/2],[B*z/2,-B,0],[D*v/2,0,-D]]
        H = neg_adj(K)
        check([H[i][i] for i in range(3)]==[-B*D,D*D*v*v/4,B*B*z*z/4], "two-axis trace")
        check(all(dot(u,apply(K,u))==0 for u in ([1,0,0],[1,z,0],[1,0,v])), "selected expectations")
    print("Exact cofactor identities, rational controls, zone thresholds and cone lifts passed.")


if __name__ == "__main__":
    census()
    lift_example()
    complex_plane_controls()
    scalars()
