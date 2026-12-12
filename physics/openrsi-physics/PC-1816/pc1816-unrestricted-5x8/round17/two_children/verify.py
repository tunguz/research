"""Replay the census selections, coupling identities and a sharp boundary example."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


CENSUS = Path(__file__).resolve().parents[2] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def census():
    data = CENSUS.read_bytes()
    check(sha256(data).hexdigest() == DIGEST, "census digest")
    rows = {r["ha_idx"]: r for r in json.loads(data)["shapes"]["6x7"]["hypergraphs"]}
    for idx, choices, count in [(27, (1, 2), 423880), (31, (2,), 1489081)]:
        row = rows[idx]
        check(row["total"] == count, "skeleton multiplicity")
        parents = [set(base) for base in row["tris"][:2]]
        children = [set(base) for base in row["tris"][2:]]
        check(parents == [{0, 1, 2}, {0, 3, 4}] and len(children) == 4, "parent bases")
        parent_rays = parents[0] | parents[1]
        for child in children:
            check(len(parent_rays & child) == 1 and 0 not in child, "child attachment")
        for p1, p2 in product(choices, [3, 4]):
            covered = {p1, p2}
            missing = [child for child in children if child.isdisjoint(covered)]
            q1, = parents[0] - {0, p1}
            q2, = parents[1] - {0, p2}
            check(all(len(child & {q1, q2}) == 1 for child in missing), "missing child")
            check(all(sum(q in child for child in missing) <= 1 for q in (q1, q2)),
                  "two missing children on one parent axis")
        print(f"6x7 type {idx}: all selected orientations pass; {count:,} skeletons.")


def moment_checks():
    for C, z1, z2 in product([F(1, 3), F(4, 5)], [F(1, 2), 1, F(7, 4)],
                             [F(2, 3), 1, F(3, 2)]):
        def endpoints(z):
            a, b = -C / (2*z), C*z / 2
            check(-C*z*z + 2*z*b == 0 and -C - 2*z*a == 0, "child form")
            return [(a, b/(b-a)), (b, -a/(b-a))]

        endpoints1, endpoints2 = endpoints(z1), endpoints(z2)
        for values in [endpoints1, endpoints2]:
            check(all(weight > 0 for _, weight in values), "positive endpoint weights")
            check(sum(w for _, w in values) == 1 and sum(v*w for v, w in values) == 0,
                  "endpoint law")
            check(sum(v*v*w for v, w in values) == C*C/4, "second moment")
        for rho, sine in [(F(-3, 5), F(4, 5)), (F(0), F(1)), (F(4, 5), F(3, 5))]:
            values = []
            mean = F(0)
            for (u, pu), (v, pv) in product(endpoints1, endpoints2):
                # Solve for h along normals (1,0) and (rho,sine).
                h2 = (v-rho*u)/sine
                norm = u*u + h2*h2
                check(norm == (u*u-2*rho*u*v+v*v)/(1-rho*rho), "Gram inverse")
                values.append(norm)
                mean += pu*pv*norm
            check(mean == C*C/(2*(1-rho*rho)), "averaged corner cost")
            span1 = endpoints1[1][0] - endpoints1[0][0]
            span2 = endpoints2[1][0] - endpoints2[0][0]
            check(values[0]-values[1]-values[2]+values[3] ==
                  -2*rho*span1*span2/(1-rho*rho), "mixed difference")
            if rho:
                check(min(values) < mean < max(values), "strict corner improvement")

    # Clearing 1-d^2 after inserting C gives a polynomial of degree at most six.
    # Seven distinct arguments certify the scalar cofactor identity.
    for k in range(1, 8):
        d = F(k, 8)
        C = 2*d*(1-d*d)
        lower = d*d-1 + 2*d*C - C*C/(2*(1-d*d))
        check(lower == (1-d*d)*(2*d*d-1), "optimized cofactor bound")


def boundary():
    # d^2=rho^2=1/2; p1=(1,0,0) and p2=(1,1,0)/sqrt(2).
    # K/d is rational for the positive endpoints with z1=1 and z2=d.
    matrix = [[0, 1, F(1, 2)], [1, -2, 0], [F(1, 2), 0, -1]]
    for ray in [[1, 0, 0], [1, 1, 0], [1, 0, 1], [1, 1, 1]]:
        check(sum(ray[i]*matrix[i][j]*ray[j] for i, j in product(range(3), repeat=2)) == 0,
              "boundary parent or child")
    cofactors = sum(matrix[i][i]*matrix[j][j]-matrix[i][j]**2
                    for i, j in [(0, 1), (1, 2), (0, 2)])
    check(cofactors == F(3, 4), "boundary strict certificate")
    # At this boundary E||h||^2 / C^2 = 1, but the explicit coupling costs 1/4.
    check(sum(matrix[i][2]**2 for i in range(2)) == F(1, 4), "strict interpolation")


if __name__ == "__main__":
    census()
    moment_checks()
    boundary()
    print("Endpoint responses, Gram interpolation, strict cofactor and boundary example passed.")
