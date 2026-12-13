#!/usr/bin/env python3
"""Recover the pinned row-step stream by independently decoding four strings.

Read the moved list blocks first. Resolve every character through List.cons,
Char.ofNat and a Nat literal. Permit only simple safe List Char abbreviations
at the cuts. Expand the four String.ofList applications back to those strings,
return the blocks to their original 'chars' locations, undo renumbering by
record order and byte-compare the entire stream. This validates structure,
not the separate kernel checker. Run test-catalogue-steps.py as well.
"""

from array import array
from collections import deque
from hashlib import sha256
from pathlib import Path
import argparse
import json
import mmap
import re
import runpy
import orjson

BASE = runpy.run_path(str(Path(__file__).with_name("test-source-catalogue.py")))
ROOT, require, encode = [BASE[k] for k in ("ROOT", "require", "line")]
DIGEST = "5f3399059e08905c14c62937ec3430b53e9c3cc32e33737b1ca9b715fd52da83"
PREFIX = 2651261285
START_EXPR, START_NAME = 46881757, 1356602
# Byte lengths of the four ASCII strings in the pinned input.
SIZES = (505440, 210600, 52650, 52650)
CHARS_NAMES = (1382803, 1401907, 1401939, 1401957)
LITERAL_IDS = (46881757, 48956096, 48956123, 48956159)


def primitives(f):
    f.seek(0)
    names = {0: ""}
    nodes = {}
    for line in f:
        r = orjson.loads(line)
        if "in" in r:
            s = r.get("str", r.get("num"))
            names[r["in"]] = names[s["pre"]] + "." + str(s.get("str", s.get("i")))
        if "ie" in r:
            nodes[r["ie"]] = r
            if r["ie"] == 98991:
                break
    for i, name, levels in [
        (1190, ".Char", []),
        (1338, ".List.nil", [0]),
        (1343, ".List.cons", [0]),
        (98766, ".Char.ofNat", []),
        (98991, ".String.ofList", []),
    ]:
        c = nodes[i]["const"]
        require(names[c["name"]] == name and c["us"] == levels, "unexpected primitive")
    for i, fn in [(98986, 1338), (98947, 1343)]:
        require(nodes[i]["app"] == dict(fn=fn, arg=1190), "bad list constructor")
    with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
        stop = mm.find(b'"ie":5532459', 0, PREFIX)
        require(stop > 0, "missing early natural literals")
        nums = {
            int(m[1]): int(m[2])
            for m in re.compile(rb'"ie":(\d+),"natVal":"(\d{1,3})"').finditer(
                mm, 0, stop
            )
        }
    chars = {
        i: nums[r["app"]["arg"]]
        for i, r in nodes.items()
        if r.get("app", {}).get("fn") == 98766 and r["app"]["arg"] in nums
    }
    f.seek(PREFIX)
    return nums, chars


def read_block(rows, size, nums, chars, cons):
    """Decode from nil to the full list, following every alias definition."""
    rev = bytearray()
    tail = 98986
    alias = None
    for r in rows:
        if alias is not None:
            require(
                set(r) == {"ie", "const"} and r["const"] == dict(name=alias, us=[]),
                "alias does not name the previous suffix",
            )
            tail = r["ie"]
            alias = None
        elif "def" in r:
            alias = r["def"]["name"]
            require(
                rev and BASE["equivalent"](r, BASE["helper"](alias, tail)),
                "bad suffix definition",
            )
        elif "in" in r:
            require(
                r["str"]["str"].startswith("DoroTail_"), "foreign name in list block"
            )
        else:
            i, app = r["ie"], r["app"]
            fn, arg = app["fn"], app["arg"]
            if fn == 98766:
                chars[i] = nums[arg]
            elif fn == 98947:
                cons[i] = chars[arg]
            else:
                require(arg == tail and fn in cons, "not a list of characters")
                rev.append(cons[fn])
                tail = i
                if len(rev) == size:
                    return tail, rev[::-1].decode("ascii")
    raise ValueError("short list block")


class Inverse(BASE["Inverse"]):
    """Learn the inverse ID map from record order, with no shift formulas."""

    def __init__(self):
        self.names = {}
        self.exprs = array("I")
        self.next_name, self.next_expr = START_NAME, START_EXPR

    def name(self, i):
        require(type(i) is int, "non-numeric name")
        return i if i < START_NAME else self.names[i]

    def expr(self, i):
        require(type(i) is int, "non-numeric expr")
        if i < START_EXPR:
            return i
        v = self.exprs[i - START_EXPR]
        require(v, "invalid forward expression reference")
        return v

    def record(self, r):
        if "in" in r:
            i = r["in"]
            require(i >= START_NAME and i not in self.names, "reused name")
            self.names[i] = self.next_name
            self.next_name += 1
        if "ie" in r:
            i = r["ie"] - START_EXPR
            require(0 <= i < 4000000, "unexpected expression index")
            if i >= len(self.exprs):
                self.exprs.extend(array("I", [0]) * (i + 1 - len(self.exprs)))
            require(not self.exprs[i], "reused expression")
            self.exprs[i] = self.next_expr
            self.next_expr += 1
        return self.restore(r)


def verify(steps, candidate):
    before, after = sha256(), sha256()
    with steps.open("rb") as source, candidate.open("rb") as f:
        left = PREFIX
        while left:
            x = source.read(min(left, 1 << 22))
            y = f.read(len(x))
            require(x and x == y, "prefix mismatch")
            before.update(x)
            after.update(y)
            left -= len(x)
        nums, chars = primitives(f)
        cons = {}
        inverse = Inverse()
        blocks, strings, changes = {}, {}, []
        next_expr, next_name = START_EXPR, START_NAME

        def records(block=None):
            nonlocal next_expr, next_name
            for line in f:
                r = orjson.loads(line)
                after.update(line)
                require(encode(r) == line, "noncanonical record")
                if "ie" in r:
                    require(r["ie"] == next_expr, "expression order")
                    next_expr += 1
                if "in" in r:
                    require(r["in"] == next_name, "name order")
                    next_name += 1
                if block is not None:
                    block.append(line)
                yield r

        for size, name, old in zip(SIZES, CHARS_NAMES, LITERAL_IDS):
            block = deque()
            root, string = read_block(records(block), size, nums, chars, cons)
            blocks[name] = block
            strings[old] = (root, string)
        compared = 0

        def compare(restored):
            nonlocal compared
            original = source.readline()
            before.update(original)
            require(
                encode(restored) == original,
                f"record mismatch after {compared} suffix records",
            )
            compared += 1

        for r in records():
            if "ie" in r and inverse.next_expr in strings:
                root, string = strings.pop(inverse.next_expr)
                require(
                    BASE["equivalent"](
                        r, {"ie": r["ie"], "app": {"fn": 98991, "arg": root}}
                    ),
                    "incorrect String.ofList expansion",
                )
                changes.append(
                    dict(
                        steps_expr=inverse.next_expr,
                        expanded_expr=r["ie"],
                        list_root=root,
                        length=len(string),
                        string_sha256=sha256(string.encode()).hexdigest(),
                    )
                )
                r = {"ie": r["ie"], "strVal": string}
            restored = inverse.record(r)
            compare(restored)
            if restored.get("in") in blocks:
                block = blocks.pop(restored["in"])
                while block:
                    compare(inverse.record(orjson.loads(block.popleft())))
        require(not source.read(1) and not blocks and not strings, "missing records")
        require(before.hexdigest() == DIGEST, "wrong reference export")
        require(
            inverse.next_name == next_name and inverse.next_expr == next_expr,
            "failed to invert the ID map",
        )
    return dict(
        steps_sha256=before.hexdigest(),
        candidate_sha256=after.hexdigest(),
        unchanged_prefix_bytes=PREFIX,
        compared_suffix_records=compared,
        decoded_characters=sum(SIZES),
        expansions=changes,
        identical_after_inverse=True,
    )


def controls():
    rows = [
        {"ie": 1, "app": dict(fn=98766, arg=456)},
        {"ie": 2, "app": dict(fn=98947, arg=1)},
        {"ie": 3, "app": dict(fn=2, arg=98986)},
        BASE["helper"](93, 3),
        {"ie": 4, "const": dict(name=93, us=[])},
        {"ie": 5, "app": dict(fn=2, arg=4)},
    ]

    def run(records):
        return read_block(records, 2, {456: 65}, {}, {}) == (5, "AA")

    require(run(rows), "failed positive control")
    bad = [
        (2, "app", "arg", 0),
        (3, "def", "value", 4),
        (3, "def", "safety", "unsafe"),
        (4, "const", "name", 94),
        (4, "const", "us", [0]),
        (5, "app", "fn", 1),
        (5, "app", "arg", 3),
    ]
    for i, k, key, value in bad:
        corrupted = orjson.loads(orjson.dumps(rows))
        corrupted[i][k][key] = value
        try:
            run(corrupted)
        except ValueError:
            continue
        raise ValueError("accepted a malformed list")
    return dict(positive_control=True, rejected_corruptions=len(bad))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--steps", type=Path, default=ROOT / "steps/catalogue/export.ndjson"
    )
    ap.add_argument(
        "--candidate", type=Path, default=ROOT / "literals/catalogue/export.ndjson"
    )
    ap.add_argument("--controls-only", action="store_true")
    args = ap.parse_args()
    res = dict(literal_controls=controls())
    if not args.controls_only:
        res.update(verify(args.steps, args.candidate))
    print(json.dumps(res, indent=2))
