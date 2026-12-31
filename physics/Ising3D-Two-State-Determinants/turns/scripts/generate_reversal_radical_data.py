"""Turn a degree-30 Macaulay certificate into packed Lean data.

    python3 turns/scripts/generate_reversal_radical_data.py --input radical.cof
    python3 turns/scripts/generate_reversal_radical_data.py --input radical.cof --check

The proof checks each coefficient of the polynomial products in the Lean
kernel. Splitting into blocks of 4096 lanes keeps the numeral elaboration
local to the populated part of each packed evaluation.
"""

import argparse
from pathlib import Path

from generate_reversal_radical import ROWS, orders, read_row, targets, weight

TARGETS = ("q0", "q4", "q5", "q7", "q8", "(q2 ++ neg q3)")
HEADER = """namespace Turns.Reversal.Poles.Rad.Grid
open Fast
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
"""
FOOTER = "\nend Turns.Reversal.Poles.Rad.Grid\n"


def code(m):
    return sum(x << (6*i) for i,x in enumerate(m))


def read_terms(f, n, degree):
    result = {}
    for _ in range(n):
        value, c = map(int, next(f).split())
        term = tuple((value >> (6*j)) & 63 for j in range(5))
        if code(term) != value or term in result or c not in (1, 2) or weight(term) > degree:
            raise ValueError("invalid packed term")
        result[term] = c
    return result


def read_steps(f):
    """Check even the steps elided or reused in the compact Lean proof."""
    degrees = [30 - max(map(weight, read_row(k))) for k in orders]
    shared = None
    for i, u in enumerate(targets(), 1):
        for j in range(1, 4):
            a, b, n = map(int, next(f).split())
            if (a,b) != (i,j) or n < 0:
                raise ValueError("invalid step header")
            v = read_terms(f, n, 10)
            cof = []
            for k in range(9):
                row, degree, n = map(int, next(f).split())
                if row != k or n < 0 or (degree != degrees[k] and (degree or n)):
                    raise ValueError("invalid cofactor header")
                cof.append(read_terms(f, n, degree))
            if j == 3 and v:
                raise ValueError("nonzero terminal remainder")
            direct = (j == 1 and i not in (4, 5)) or (j == 3 and i in (3, 6))
            if direct:
                if any(cof) or v != {tuple(3*x for x in m): c for m,c in u.items()}:
                    raise ValueError("unexpected direct cube")
            elif not any(cof):
                raise ValueError("missing cofactor")
            if j == 3 and i == 2:
                shared = (u, cof)
            if j == 3 and i in (4, 5) and (u, cof) != shared:
                raise ValueError("expected the shared third cube")
            yield i, j, v, cof
            u = v
    if f.read().strip():
        raise ValueError("unexpected trailing data")


def packed(t):
    words = [(v << 30) + code(m) for m,v in sorted(t.items(), key=lambda x:x[0][::-1])]
    records = []
    for j in range(0, len(words), 128):
        chunk = words[j:j+128]
        bits = sum(v << (42*i) for i,v in enumerate(chunk))
        records.append(f"({len(chunk)},0x{bits:x})")
    return "packed [\n    " + ",\n    ".join(records) + "]"


def index(m):
    a,b,e,g,h = m
    return a + 27*(b + 31*(e + 29*(g + 16*h)))


def render(t):
    rows = {}
    for m,c in t.items():
        k,j = divmod(index(m), 4096)
        rows[k] = rows.get(k, 0) + (c << (2*j))
    bounds = tuple(map(max, zip(*t))) if t else (0,0,0,0,0)
    chunks = [f"({k*4096},lane30 0x{n:x})" for k,n in sorted(rows.items())]
    return "⟨join [\n    " + ",\n    ".join(chunks) + f"],\n    {sum(t.values())}, {bounds}⟩"


def basis():
    t = "import Turns.ReversalPolesRadGrid\n\n/-! # Evaluations of the nine polynomials on the nonzero chart -/\n\n" + HEADER
    for n in orders:
        t += f"""
def s{n} : Summary := {render(read_row(n))}

theorem checked{n} : Correct box 30 s{n} G{n} :=
  summarized (by decide +kernel)
"""
    return t + FOOTER


def values(steps):
    t = "import Turns.ReversalPolesRadBasis\n\n/-! # Intermediate values for successive cubing -/\n\n" + HEADER
    t += "\ndef common : List Summary := [" + ", ".join("s"+str(n) for n in orders) + "]\n"
    t += "\ntheorem common_correct : List.Forall₂ (Correct box 30) common archive :=\n  "
    t += "".join(f".cons checked{n} (" for n in orders) + ".nil" + ")"*len(orders) + "\n"
    for i,j,v,cof in steps:
        if j == 1:
            term = packed(v) if any(cof) else "cube " + TARGETS[i-1]
            t += f"\ndef u{i} : Chain := {term}\n"
        if j == 2:
            term = packed(v) if v else "[]"
            t += f"\ndef v{i} : Chain := {term}\n"
    return t + FOOTER


def identity(i,j,cof):
    t = "import Turns.ReversalPolesRadValues\n\n/-! # Verification of a degree-30 ideal identity after dehomogenization -/\n\n" + HEADER
    t += f"\ndef co{i}{j} : List Summary := [\n  " + ",\n  ".join(render(h) for h in cof) + "]\n"
    x = (TARGETS[i-1], f"u{i}", f"v{i}")[j-1]
    y = (f"u{i}", f"v{i}", "([] : Chain)")[j-1]
    t += f"""
theorem check{i}{j} :
    Fast.check box 30 24 (cube {x} ++ neg {y}) (common.zip co{i}{j}) = true := by
  decide +kernel
"""
    return t + FOOTER


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    def output(tag, text):
        path = ROWS / f"ReversalPolesRad{tag}.lean"
        if args.check:
            if path.read_text() != text:
                raise ValueError(f"generated data differs: {path}")
        else:
            path.write_text(text)
        print(path.name, len(text.encode()), flush=True)

    with args.input.open() as f:
        steps = list(read_steps(f))
    output("Basis", basis())
    output("Values", values(steps))
    for i,j,_,cof in steps:
        # The third cubes for cases 2, 4 and 5 have the same input.
        if any(cof) and (j != 3 or i <= 2):
            output(f"Eval{i}{j}", identity(i,j,cof))


if __name__ == "__main__":
    main()
