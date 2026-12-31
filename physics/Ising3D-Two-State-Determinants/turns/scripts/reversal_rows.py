"""Render the seven reduced primary identities as packed Lean literals.

Generate the p22in*.txt and p22cof*.txt files first with
generate_reversal_primary.py --output DIRECTORY. Only the two factors
are rendered. Lean checks their products against independently defined
targets, so no output of the external solver is assumed correct.
"""

import argparse
from pathlib import Path

CASES = (-8, 2, 4, 5, 7, 8, 0)
OUT = Path(__file__).resolve().parents[1] / "Turns"


def readrows(directory, q, cofactor):
    path = directory / f"p22{'cof' if cofactor else 'in'}{q}.txt"
    with path.open() as stream:
        weights = [2, 2, 2, 1, 1, 2, 1] + ([2] if q else [])
        if list(map(int, next(stream).split())) != [len(weights), *weights]:
            raise ValueError(f"{path} has unexpected weights")
        if cofactor and list(map(int, next(stream).split())) != [16 if q else 8, 32]:
            raise ValueError(f"{path} has unexpected target degree")
        for index, header in enumerate(stream):
            if cofactor:
                j, w, count = map(int, header.split())
                if j != index:
                    raise ValueError(f"{path} has unexpected row number {j}")
            else:
                w, count = map(int, header.split())
                if w == -32:  # The target is defined in ReversalFiniteTarget.
                    return
            rows = {}
            for _ in range(count):
                packed, c = map(int, next(stream).split())
                h, g, e, b, a, d, r, z = [(packed >> (6 * j)) & 63 for j in range(8)]
                if not (0 <= packed < 1 << (6 * len(weights)) and c in (1, 2)
                        and 2 * (h + g + e + d + z) + b + a + r == w):
                    raise ValueError(f"invalid term in {path} row {index}")
                # Homogeneity determines r. Two bits per digit in the
                # text file are stretched to 32 by ReversalFiniteLiteral.
                key = h + 17 * g + 289 * e + 4913 * z
                shift = 2 * (b + 33 * a + 1089 * d)
                old = rows.get(key, 0)
                if (old >> shift) & 3:
                    raise ValueError(f"duplicate monomial in {path} row {index}")
                rows[key] = old + (c << shift)
            yield w, rows


def emit(name, n, rows):
    bins = [[] for _ in range(n)]
    for k, v in rows.items():
        bins[k % n].append(f"({k},inflate 0x{v:x})")
    chunks = ("[" + ",\n".join(values) + "]" for values in bins)
    return f"def {name} : List Input := [\n" + ",\n".join(chunks) + "]\n"


def generate(directory, q, name):
    n = 48 if q else 8
    tags = ([4] if q else []) + [12, 18, 8, 24, 10, 30, 14, 16, 20, 22]
    left = list(readrows(directory, q, False))
    right = list(readrows(directory, q, True))
    if not len(left) == len(right) == len(tags):
        raise ValueError(f"unexpected number of rows for q = {q}")
    src = f"""import Turns.ReversalFiniteLiteral
import Turns.ReversalFiniteBlocks

/-! # Packed homogeneous multiplication tables for the uniform case q = {q} -/
noncomputable section
namespace Turns.Reversal.Conv.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
"""
    for tag, (w, lhs), (v, rhs) in zip(tags, left, right):
        if w + v != 32 or w != (tag // 3 if tag % 3 == 0 else tag):
            raise ValueError(f"unexpected degree for q = {q}, order {tag}")
        src += emit("f" + str(tag), n, lhs) + emit("a" + str(tag), n, rhs)
        src += (f"def e{tag} : Pieces {n} := ⟨{w}, fun i => f{tag}.getD i.val [], "
                f"fun i => a{tag}.getD i.val []⟩\n")
    src += f"def rows : List (Pieces {n}) := [" + ",".join("e" + str(tag) for tag in tags) + "]\n"
    return src + f"end Turns.Reversal.Conv.{name}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--case", type=int, action="append", choices=CASES)
    args = parser.parse_args()
    for q in args.case or CASES:
        name = "Q" + str(q).replace("-", "N")
        path = OUT / f"ReversalFinite{name}.lean"
        src = generate(args.directory, q, name)
        if args.check:
            if path.read_text() != src:
                raise ValueError(f"row data mismatch in {path}")
        else:
            path.write_text(src)
        print(path.name, flush=True)


if __name__ == "__main__":
    main()
