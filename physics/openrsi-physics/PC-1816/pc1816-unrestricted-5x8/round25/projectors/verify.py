"""Integer replay of exclusions stable under independent qutrit projector perturbations."""
import gzip
import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("integer_forms", HERE.parents[1] / "round23/arcs/verify.py")
forms = module_from_spec(spec)
spec.loader.exec_module(forms)
add, conj, times = forms.add, forms.conj, forms.times
require, positive = forms.require, forms.positive
ZERO = (0, 0)
ONE = (1, 0)
BASES = ((0, 2, 3), (0, 4, 5), (1, 6, 7), (1, 8, 9))


def scale(k, z):
    return (k*z[0], k*z[1])


def inner(x, y):
    terms = [times(conj(a), b) for a, b in zip(x, y)]
    return tuple(map(sum, zip(*terms)))


def nominal_rays(sign):
    rays = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO]]
    for i, (a, b, c, d) in enumerate(((2, 5, -3, 5), (9, 10, 3, 5),
                                      (1, 2, -sign, 2), (3, 4, sign, 2))):
        h = 1 - i//2
        for amplitude, transverse in ((b, a), (a, -b)):
            ray = [ZERO]*3
            ray[h], ray[2] = scale(amplitude, (d, -c)), scale(transverse, (d, c))
            rays.append(ray)
    for base in BASES:
        require(all(inner(rays[k], rays[k])[0] > 0 for k in base), "nonzero ray")
        require(all(inner(rays[k], rays[l]) == ZERO for k in base for l in base if k < l),
                "nominal basis orthogonality")
    return rays


def fifth_restriction(h, j):
    # Transpose the output index. The fifth slot lies perpendicular to sum_a |a,a>.
    corrected = [[add(h[i][k], scale(-1, j[3*(i//3)+k%3][3*(k//3)+i%3]))
                  for k in range(9)] for i in range(9)]
    kernel = [{i: ONE} for i in range(9) if i//3 != i%3]
    kernel += [{i: ONE, 8: (-1, 0)} for i in (0, 4)]
    positive(forms.restrict(corrected, kernel))


def cap_restriction(h, beta, ray, radius):
    # Multiply H + beta * ((I x P)/delta^2 - I) by the positive delta numerator
    # squared times the squared norm of the unnormalized integer ray.
    norm = inner(ray, ray)[0]
    weight = radius**2 * norm
    def entry(i, j):
        z = scale(weight, h[i][j])
        if i//3 == j//3:
            projector = times(ray[i%3], conj(ray[j%3]))
            z = add(z, scale(beta * 1000**2, projector))
        return add(z, (-weight*beta, 0)) if i == j else z
    positive([[entry(i, j) for j in range(9)] for i in range(9)])


def verify(path, sign, expected_radius):
    with gzip.open(path, "rt") as stream:
        cert = json.load(stream)
    radius = cert["radius_per_mille"]
    require(cert["orientation"] == sign and type(radius) is int and radius == expected_radius,
            "certificate geometry and radius")
    rays = nominal_rays(sign)
    residual = [[ZERO]*3 for _ in range(3)]
    require(len(cert["rows"]) == len(cert["slot_PPT"]), "word count")
    for row, raw_slots in zip(cert["rows"], cert["slot_PPT"]):
        word, raw_h, raw_j, betas = row
        require(len(word) == len(set(word)) == len(betas) and
                all(any(k in base for k in word) for base in BASES) and
                all(type(k) is int and 0 <= k < 10 for k in word), "four-setting word")
        h, j = forms.hermitian(raw_h, 9), forms.hermitian(raw_j, 9)
        positive(j)
        fifth_restriction(h, j)
        require(len(raw_slots) == len(word), "one transpose witness per selected label")
        for k, beta, raw in zip(word, betas, raw_slots):
            require(type(beta) is int and beta >= 0, "nonnegative cap multiplier")
            old = forms.hermitian(raw, 9)
            positive(old)
            # Input transpose preserves nonnegativity on every old product term.
            corrected = [[add(h[i][j], scale(-1, old[3*(j//3)+i%3][3*(i//3)+j%3]))
                          for j in range(9)] for i in range(9)]
            cap_restriction(corrected, beta, rays[k], radius)
        for a in range(3):
            for b in range(3):
                for i in range(3):
                    residual[a][b] = add(residual[a][b], scale(-1, h[3*i+a][3*i+b]))
    positive(residual)
    print(f"PASS orientation {sign:+d}, projector radius {radius}/1000, "
          f"{len(cert['rows'])} partial words, full marginal inequality.")


if __name__ == "__main__":
    for sign, name in ((1, "same"), (-1, "opposite")):
        verify(HERE / f"{name}.json.gz", sign, 20)
