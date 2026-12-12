"""Transfer the eleven repeated-word certificates to a tube of five-basis geometries."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json

from verify import state_inequalities, old, h, check


def traceless_coordinates(H):
    # Pair H with a traceless Hermitian with two free real diagonal entries
    # and three complex upper entries represented in the basis (1,omega).
    a,b,c = [H[k][k].a for k in range(3)]
    coords = [a-c,b-c]
    for j,k in combinations(range(3),2):
        v = H[j][k]
        coords.extend((2*v.a-v.b,2*v.b-v.a))
    return coords


def transfer_form(first, second, shared):
    w1,H1 = first
    w2,H2 = second
    planes = [old.LINES[i] for i in sorted(set(w1)&set(w2))]
    lines = [old.perp(old.LINES[i],old.LINES[j]) for i,j in product(w1,w2) if i!=j]
    baseline = old.combine((old.ONE,H1),(old.ONE,H2))
    if shared is None:
        change = old.combine((old.E(-1),old.ID))
    else:
        n = h.dot(shared,shared)
        change = old.combine((old.E(2),old.outer(shared,shared)),(old.ZERO-n,old.ID))
    for k in range(24):
        M = old.combine((old.E(2**k),baseline),(old.ONE,change))
        if all(h.positive_on_plane(M,v) for v in planes) and all(old.positive_on_ray(M,v) for v in lines):
            return M
    raise ValueError("no repeated-word pair certificate")


def transfer_radius(M, weights, normalized):
    m = traceless_coordinates(M)
    coeff = {int(k):Q(v) for k,v in weights.items()}
    check(all(v>0 for v in coeff.values()), "sign of transfer weight")
    check(all(sum(weight*normalized[k][j] for k,weight in coeff.items())==-m[j] for j in range(8)),
          "transfer sum must be scalar")
    trace = sum(M[j][j].a for j in range(3))
    norm_sq = sum((z*z.conj()).a for row in M for z in row)
    # Spectral diameter squared is at most twice the squared Frobenius norm.
    diameter = isqrt(2*norm_sq)+1
    check(trace<0 and diameter*diameter>=2*norm_sq, "pair trace and diameter")
    return -Q(trace)/(9*sum(coeff.values())+Q(27,4)*diameter)


def main():
    weights = json.loads((Path(__file__).with_name("tube_weights.json")).read_text())
    normalized = {k:[Q(v,1 if k<18 else 3) for v in traceless_coordinates(H)]
                  for k,H in state_inequalities().items()}
    rays,settings = old.points_and_settings()
    records = old.expose_words(rays,settings)
    margins = {}
    for i,j in combinations(range(1,12),2):
        common = settings[i]&settings[j]
        shared = rays[next(iter(common))] if common else None
        M = transfer_form(records[i], records[j], shared)
        margins[i,j] = transfer_radius(M,weights.pop(f"{i},{j}"),normalized)
    check(not weights and min(margins.values())==Q(14,10557)>Q(1,755),"eleven words")
    check(min(margins[i,j] for i,j in combinations(range(3,12),2))==Q(8,4047)>Q(1,506),
          "nine words")
    check(Q(1,3)<Q(3,5)**2 and Q(9,4)**2>5, "pair-geometry perturbation constants")
    print("All-state closed projector tubes: at least 11 settings at 1/755 and at least 9 at 1/506.")


if __name__ == "__main__":
    main()
