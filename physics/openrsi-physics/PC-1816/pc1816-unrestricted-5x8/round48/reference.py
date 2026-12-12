"""Check the two counts and the quantum support on the record at product 45."""
from collections import Counter
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
CONTROL = HERE.parent / "round43" / "controls"
spec = spec_from_file_location("r43control", CONTROL / "verify.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


def representatives(side):
    # First occurrence of each complex line, including rephasings.
    rays, labels = [], []
    for basis in side:
        for _, v in basis:
            for i, w in enumerate(rays):
                if ref.abs2(ref.inner(v, w)) == ref.norm(v) * ref.norm(w):
                    labels.append(i)
                    break
            else:
                labels.append(len(labels))
            rays.append(v)
    return rays, labels


def stats(a, b):
    u, labels = representatives(a)
    v, other = representatives(b)
    return Counter(
        (count, sum(ref.inner(u[i], v[j]) == ref.Z for j in set(other)))
        for i, count in Counter(labels).items()
    )


if __name__ == "__main__":
    a, b = ref.cabello()
    mask, marginal = ref.check_decompositions(a, b)
    ref.require(mask == json.loads((CONTROL / "cabello.json").read_text()), "mask mismatch")
    ref.verify_cabello(mask, a, b, marginal)
    ref.require(stats(a, b) == {(1, 3): 12, (1, 8): 3}, "Alice counts")
    ref.require(stats(b, a) == {(1, 3): 18, (3, 2): 3}, "Bob counts")
    print("PASS Cabello 5x9, 33 geometric rays, R=3, H=33, union size 36")

