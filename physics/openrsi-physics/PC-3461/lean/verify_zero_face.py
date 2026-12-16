"""Replay the six-state fixed-slope obstruction for the small-K limiting faces."""

import re
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_zero_cone as cone

NAMESPACE = "PC3461.Projection.Zero.Face."
MODULES = {
    "ZeroFaceSchur": ["sound6"],
    "ZeroFaceVertices": ["checkedC", "checkedE"],
    "ZeroFaceScore": ["vertex_pos"],
    "ZeroFaceMatrix": ["tile_pos", "tile_growth"],
    "ZeroFaceBoxes": ["positiveC", "positiveE", "Box.positive"],
    "ZeroFaceForward": [
        "Return.early_barrier", "Return.late_barrier", "Return.comparison", "Return.box"
    ],
    "ZeroFaceGrowth": [
        "energy_deriv", "Linear.growth", "Linear.exponential_bound",
        "FixedCap.limit", "cap_obstruction",
    ],
    "ZeroFacePlane": [
        "Gram.strict_det", "Gram.original_det", "Gram.original_left",
        "Gram.positive", "plane_test",
    ],
    "ZeroFacePosition": [
        "gp_deriv", "gp_time", "s_deriv", "position_deriv",
        "position_rate", "sixth_row", "fixed_position",
    ],
    "ZeroFaceCorrect": ["corrected_five", "Elapsed.correct", "terminal_test"],
}


def check_forms():
    """Compare the Lean constants to every entry in the two C++ arrays."""
    src = (cone.HERE.parent / "research/detached/zero_faces.cpp").read_text()
    lean = (cone.HERE / "ZeroFaceVertices.lean").read_text()
    for name in ("C", "E"):
        data = src.split("constexpr int " + name + "[6][6] =")[1].split(";")[0]
        c = list(map(int, re.findall(r"-?\d+", data)))
        decl = lean.split("def " + name + " : Form := ⟨")[1].split("⟩")[0]
        entries = list(map(int, decl.split(",")))
        if len(c) != 36 or len(entries) != 16:
            raise SystemExit("Unexpected matrix representation")
        upper = {(i, j): entries[k] for k, (i, j) in enumerate(
            (i, j) for i in range(5) for j in range(i, 5)
        )}
        upper[5, 5] = entries[-1]
        expected = [
            upper.get((min(i, j), max(i, j)), 0) for i in range(6) for j in range(6)
        ]
        if expected != c:
            raise SystemExit("Lean and C++ matrix mismatch for " + name)
        print("PASS matrix", name, "matches all 36 C++ entries", flush=True)


def main():
    check_forms()
    with TemporaryDirectory(prefix="pc3461-zero-face-") as tmp:
        path = Path(tmp)
        cone.setup(path)
        for module, targets in cone.TARGETS.items():
            if module != "ZeroConeCover":
                cone.check(path, module, [cone.NAMESPACE + t for t in targets])
        names = []
        for module, targets in MODULES.items():
            batch = [NAMESPACE + t for t in targets]
            cone.check(path, module, batch)
            names.extend(batch)
        print("PASS", len(names), "new results across", len(MODULES), "modules", flush=True)
        cone.replay(path, "ZeroFaceCorrect", names)


if __name__ == "__main__":
    main()
