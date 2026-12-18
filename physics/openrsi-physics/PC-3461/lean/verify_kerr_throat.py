"""Compile and replay the separate angular BF comparison with pinned Lean."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_projection import HERE, command, setup


def main():
    module = "KerrThroatBF"
    source = HERE / (module + ".lean")
    data = source.read_bytes()
    with TemporaryDirectory(prefix="pc3461-throat-") as tmp:
        base = Path(tmp)
        setup(base)
        (base / source.name).write_bytes(data)
        print(source.name, "SHA256", sha256(data).hexdigest())
        report = command(
            ["lean", "-DwarningAsError=true", "-o", module + ".olean", source.name], base
        )
        print(report)
        names = ("scalar_iff", "isolated_root", "no_bf_violation")
        expected = [
            f"'PC3461.KerrThroat.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for n in names
        ]
        if report.splitlines() != expected:
            raise SystemExit("Unexpected angular comparison reports")
        replay = command(["leanchecker", "--verbose", module], base)
        print(replay)
        if "replaying " + module not in replay or data != source.read_bytes():
            raise SystemExit("Missing replay or source changed")
        print("PASS 3 axiom reports and kernel replay of the angular comparison")


if __name__ == "__main__":
    main()
