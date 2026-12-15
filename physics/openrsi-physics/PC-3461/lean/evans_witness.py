"""Turn untrusted, compressed integer arrays into Lean declarations.

The only numerical operation performed here is addition to propose endpoint
values. Lean recomputes those values and checks every polynomial identity
and bound used in the proof. Nothing is run by the kernel as native code.
"""
import json
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "evans_data"


def read(name):
    return json.loads(zlib.decompress((SOURCES / f"{name}.json.z").read_bytes()))


def literal(a, packed=False):
    if isinstance(a, int):
        return str(a)
    if packed and len(a) == 232:
        return 'evPacket% "' + ",".join(map(str, reversed(a))) + '"'
    return "![" + ", ".join(literal(x, packed) for x in a) + "]"


def ends(p):
    start = 0 if p['c'] == 0 else -1
    l = [[sum(a*start**i for i, a in enumerate(row)) for row in col] for col in p["p"]]
    r = [[sum(row) for row in col] for col in p["p"]]
    return l, r


def modules(name):
    z = read(name)
    prefix = "EvansSample" + name[0].upper() + name[-1]
    ns = "PC3461.Evans.Pack." + prefix
    common = f"""set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 4096
namespace {ns}
"""
    yield prefix, f"""import EvansWitness
{common}
def a : Grid := {literal(z["a"])}
def g : Row := {literal(z["g"])}
theorem coarse : inputOK g ∧ ∀ i j, inputOK (a i j) := by decide +kernel
#print axioms coarse
end {ns}
"""
    for i, p in enumerate(z["pieces"]):
        l,r = ends(p)
        yield prefix + "P" + str(i), f"""import {prefix}
{common}
def start{i} : Values := {literal(l)}
def finish{i} : Values := {literal(r)}
private def pack{i} : Values := {literal(p["p"], packed=True)}
theorem piece{i} : Piece {p["c"]} {p["m"]} a g start{i} finish{i} :=
  ⟨pack{i}, by decide +kernel⟩
#print axioms piece{i}
end {ns}
"""
    k = len(z["pieces"]) - 1
    imports = "".join(f"import {prefix}P{i}\n" for i in range(k+1))
    declarations = []
    for i in range(k+1):
        desc = f"Walk a g start0 {i} {2**(k-i)} finish{i}"
        step = (f".step through{i-1} (by decide +kernel)" if i else ".start")
        declarations.append(f"theorem through{i} : {desc} :=\n"
            f"  {step} ⟨by decide, by decide, by decide⟩ piece{i}\n")
    yield prefix + "All", (imports + "import EvansWalk\n" + common +
                            "\n".join(declarations) +
                            f"#print axioms through{k}\nend {ns}\n")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--name", choices=("inner0", "inner1", "outer0", "outer1"))
    args = parser.parse_args()
    for family in [args.name] if args.name else ("inner0", "inner1", "outer0", "outer1"):
        for filename, source in modules(family):
            (args.out / (filename + ".lean")).write_text(source)
