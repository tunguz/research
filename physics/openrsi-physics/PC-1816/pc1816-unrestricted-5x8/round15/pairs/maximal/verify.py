"""Verify the exact clique number at the specified positive CKM point and I/3."""

import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
H51 = HERE.parents[2] / "round13/order5_h51"
sys.path.insert(0, str(H51 / "grid"))
from certify_point import run_point

ROW = {
    "index": "round15-positive",
    "label": "positive rational point",
    "unitary": {
        "kind": "ckm", "sc": 1,
        "half_angle_fractions": ["9/25", "11/50", "8/25", "1/32"],
    },
    "diagonal_weights": [1, 1, 1],
}


def main():
    certificate = HERE / "witnesses.json.gz"
    saved = json.loads(gzip.decompress(certificate.read_bytes()))
    if saved["point"] != ROW["index"] or saved["marginal"] != "diagonal":
        raise ValueError("unexpected point or marginal")
    with TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        positive = scratch / "positive"
        maximum = scratch / "maximum"
        for source, binary in ((H51 / "grid/positive.cpp", positive),
                               (H51 / "points/maximum_clique.cpp", maximum)):
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            source, "-o", binary], check=True)
        # Mark every pair for a compatibility attempt. Exact cone tests must
        # pass before any edge can be removed from the resulting upper graph.
        proposal = scratch / "proposal"
        proposal.write_bytes(bytes(729*92))
        result = run_point(ROW, False, proposal, saved["clique"], positive,
                           maximum, certificate, saved)
    if (result["lower"], result["upper"], result["viable_words"]) != (46, 46, 729):
        raise ValueError(f"incomplete certificate: {result}")
    print("Exact clique number 46 at I/3. All 729 word cones contain I/3.")


if __name__ == "__main__":
    main()
