"""Kernel and Nanoda replay of the sharpened order-zero slope test."""

from pathlib import Path
from tempfile import TemporaryDirectory

import verify_zero_direct as direct

NAMESPACE = "PC3461.Projection.Zero.Strip."
MODULES = {
    "ZeroStripRows": ["Box.rate", "Box.bound", "Box.rows"],
    "ZeroStripReturn": ["Ray.tangent", "Ray.obstruction", "tangent"],
    "ZeroStripGrowth": ["Segment.mode", "Segment.rows", "Segment.growth"],
    "ZeroStripPrimitive": ["envelope", "Segment.warp_rate", "Segment.warp_change"],
    "ZeroStripSlope": [
        "Segment.compare_log", "Segment.log_error", "Segment.coefficients",
        "Segment.slope_test",
    ],
    "ZeroStripFree": [
        "Column.triangle", "Column.locate", "Segment.exclude_column",
        "Segment.free_slope",
    ],
}


def main():
    with TemporaryDirectory(prefix="pc3461-zero-strip-") as tmp:
        path = Path(tmp)
        direct.setup(path)
        for module, targets in direct.TARGETS.items():
            direct.check(path, module, [direct.NAMESPACE + t for t in targets])
        names = []
        for module, targets in MODULES.items():
            batch = [NAMESPACE + t for t in targets]
            direct.check(path, module, batch)
            names.extend(batch)
        print("PASS", len(names), "new results across", len(MODULES), "modules", flush=True)
        direct.replay(path, "ZeroStripFree", names)


if __name__ == "__main__":
    main()
