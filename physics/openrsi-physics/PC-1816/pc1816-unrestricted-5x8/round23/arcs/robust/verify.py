"""Replay the full-projector perturbation certificate for the [0,29] squared arc."""
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("equatorial_arcs", HERE.parent/"verify.py")
arcs = module_from_spec(SPEC)
SPEC.loader.exec_module(arcs)


def main():
    payload = HERE/"certificate.json.gz"
    bounds = arcs.verify(payload)
    arcs.require(bounds == ((0,29),(0,29)), "nominal rectangle")
    with gzip.open(payload, "rt") as f:
        data = json.load(f)
    arcs.require(data["swap"] is True and data["modes"] == [list(pair) for pair in arcs.PAIRS],
                 "six nominal words and symmetry group")

    load = 20000
    bound = 0
    for modes, triangle in zip(data["modes"], data["H"]):
        h = arcs.hermitian(triangle, 18)
        bound = max(bound, max(sum(abs(x)+abs(y) for x,y in row) for row in h))
        for i in range(18):
            h[i][i] = arcs.add(h[i][i], (-load,0))
        for anchor, mode in enumerate(modes):
            arcs.check_mode(h, anchor, mode, bounds[anchor])
    denominator = 15000
    arcs.require(bound == 127313673, "Hermitian row norm bound")
    arcs.require(load*(denominator**2-1) > 2*bound*denominator, "positive perturbed restrictions")
    print(f"PASS [0,29] squared, six words, load {load}, norm bound {bound}, radius 1/{denominator}")


if __name__ == "__main__":
    main()
