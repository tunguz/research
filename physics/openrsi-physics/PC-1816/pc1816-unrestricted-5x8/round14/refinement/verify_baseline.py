#!/usr/bin/env python3
"""Reconstruct the depth-20 membership digest using the original Round 13 partition."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from coverage import OLD_DIGEST, coords_path, require

OLD = HERE.parents[1] / "round13/order5_h51/boxes"
sys.path.insert(0, str(OLD))
from verify_boxes import partition


class Membership:
    def __init__(self):
        self.flags = bytearray(2 << 20)

    def write(self, line):
        if not line.strip():
            return
        sign, depth, coords, grade = json.loads(line)
        if grade != "all_states_empty":
            return
        size = 1 << (20 - depth)
        start = (sign < 0) * (1 << 20) + size * coords_path(depth, coords)
        self.flags[start : start + size] = bytes([1]) * size


def main():
    check = Membership()
    result = partition(False, 20, check)
    require(result == json.loads((OLD / "partition.json").read_text())[1], "round-thirteen receipt")
    require(sha256(check.flags).hexdigest() == OLD_DIGEST, "round-thirteen baseline membership")
    print("Original depth-20 membership reproduced for both sheets.")


if __name__ == "__main__":
    main()
