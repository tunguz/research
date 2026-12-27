"""Run Neon's 7a and 7c-i mutations through the production path collector.

Requires an expanded positive rebuild and its raw stage4-clock inputs.
Run with Python 3.11 or newer. Only disposable copies are changed. This
tests two collector guards, leaving the correctness of the sweep itself
and the provenance of the input prices as separate obligations.
"""
import argparse
import math
from pathlib import Path
import shutil
import struct
import sys
import tempfile


PRODUCTION = Path(__file__).resolve().parents[1] / "positive-reconstruction"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("tmp/whole-audit-repeat"),
                        help="expanded rebuild directory containing positive/")
    parser.add_argument("--raw", type=Path, help="parent of stage4-clock/ (defaults to WORK/..)")
    args = parser.parse_args()
    work = args.work.resolve()
    raw = args.raw.resolve() if args.raw else work.parent
    positive = work / "positive"

    sys.dont_write_bytecode = True
    sys.path.insert(0, str(PRODUCTION))
    import collect
    require(Path(collect.__file__).resolve() == PRODUCTION / "collect.py", "unexpected collector")

    groups = collect.groups(raw)
    require(groups == collect.read(positive / "products/groups.json"), "group mismatch")
    group = groups[15]
    require(group["g"] == 15, "missing group 15")
    costs = collect.march.prices(groups, positive / "prices.json")
    meta = collect.read(positive / "ranges/steps.json")
    n = meta["cells"]
    offsets, lines = collect.plan(groups, n)
    require(n == 512 and offsets == meta["offsets"], "range grid mismatch")
    require((positive / "ranges/plan").read_text().splitlines() == lines, "range plan mismatch")
    expected = collect.read(positive / "paths.json")["p15"]
    require(expected == collect.read(PRODUCTION / "paths.json")["p15"], "p15 differs from pin")

    with tempfile.TemporaryDirectory(prefix="neon-p15-") as tmp:
        tree = Path(tmp)
        for rel in ("ranges/p15.bin", "sweep/p15.plan", "sweep/p15.trace", "sweep/p15.end"):
            (tree / rel).parent.mkdir(exist_ok=True)
            shutil.copyfile(positive / rel, tree / rel)

        def verify():
            return collect.verify_path(tree, group, -1, n, offsets["p15"],
                                       costs, collect.march.launch(group))

        require(verify() == expected, "baseline p15 record mismatch")
        print("PASS p15 baseline matches the recorded path and its hashes")
        # The plan starts with two speeds and 4*n launch values. Each slab
        # has a step count and nine charges. Target the first fee of slab 50.
        cases = (("7a", "plan", 2 + 4*n + 50*10 + 1, lambda x: x/2),
                 ("7c-i", "end", 0, lambda x: x + 1e-6))
        for case, suffix, index, mutate in cases:
            path = tree / "sweep" / ("p15." + suffix)
            clean = path.read_bytes()
            before, = struct.unpack_from("<d", clean, 8*index)
            after = mutate(before)
            require(math.isfinite(after) and after > 0 and after != before, "invalid mutation")
            changed = bytearray(clean)
            struct.pack_into("<d", changed, 8*index, after)
            path.write_bytes(changed)
            try:
                verify()
            except ValueError as exc:
                if exc.args != ("p15 " + suffix,):
                    raise
                print(f"REJECT {case} {path.name}[{index}] {before!r} -> {after!r} ({exc})")
            else:
                raise RuntimeError(f"collector accepted mutation {case}")
            path.write_bytes(clean)
            require(verify() == expected, f"restored p15 record mismatch after {case}")
            print(f"PASS restored p15 after {case}")


if __name__ == "__main__":
    main()
