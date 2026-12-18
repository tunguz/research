"""Fresh Lean and Nanoda replay of the order-zero direct return test."""

from pathlib import Path
from tempfile import TemporaryDirectory

from verify_zero_cone import check, replay, setup

NAMESPACE = "PC3461.Projection.Zero.Direct."
TARGETS = {
    "ZeroDirectRows": ["Box.rows", "Box.rate", "Box.expand"],
    "ZeroDirectReturn": ["Ray.control", "Ray.upper", "Ray.tangent", "Ray.obstruction"],
    "ZeroDirectJacobian": ["jacobian"],
    "ZeroDirectBounds": ["Background.ratio", "Background.box", "Background.tangent"],
}


def main():
    with TemporaryDirectory(prefix="pc3461-zero-direct-") as tmp:
        directory = Path(tmp)
        setup(directory)
        names = []
        for module, targets in TARGETS.items():
            batch = [NAMESPACE + t for t in targets]
            check(directory, module, batch)
            names.extend(batch)
        replay(directory, "ZeroDirectBounds", names)


if __name__ == "__main__":
    main()
