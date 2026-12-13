#!/usr/bin/env python3
"""Invert the catalogue tail factorization independently of its generator.

The original export is pinned. Only fresh, safe List Char definitions naming
the preceding partial list may be inserted. Expand each exactly once in the
following application, undo expression and name renumbering, then compare
every original NDJSON record, including all proof bodies. Requires orjson.
This checks structural identity after expansion, not kernel acceptance.
"""

import argparse
from bisect import bisect_left
from hashlib import sha256
import json
from pathlib import Path
import orjson


ROOT = Path(__file__).resolve().parents[1] / ".lake/source"
ORIGINAL = "43427b278aede95d682f4821cc0cf044aaf6b0df365495b84286764da10f705a"
PREFIX = 2_687_161_002  # through the first cons of TitsText.chars, inclusive
FIRST_NAME = 1_382_804
FIRST_INDEX = 47_431_319
TAG = "DoroTail_"
EXPR = {"ie", "type", "value", "fn", "arg", "body", "struct", "rhs"}
NAME = {"in", "name", "pre", "typeName", "induct", "ctor", "param"}
NAME_LIST = {"levelParams", "all", "ctors"}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def line(record):
    return orjson.dumps(record) + b"\n"


def equivalent(a, b):
    # Keep zero, false and 0.0 distinct. JSON object order is immaterial.
    return orjson.dumps(a, option=orjson.OPT_SORT_KEYS) == orjson.dumps(
        b, option=orjson.OPT_SORT_KEYS
    )


def helper(name, expr):
    return {
        "def": {
            "all": [name],
            "hints": {"regular": 0},
            "levelParams": [],
            "name": name,
            "safety": "safe",
            "type": 7715,
            "value": expr,
        }
    }


class Inverse:
    def __init__(self):
        self.cuts = []
        self.insertions = []
        self.previous = FIRST_INDEX
        self.consumed = 0

    def name(self, i):
        require(type(i) is int, "non-integer name index")
        if i < FIRST_NAME:
            return i
        require(i >= FIRST_NAME + len(self.cuts), f"unexpected alias name reference {i}")
        return i - len(self.cuts)

    def expr(self, i):
        require(type(i) is int, "non-integer expression index")
        if i <= FIRST_INDEX:
            return i
        j = bisect_left(self.insertions, i)
        require(
            j == len(self.insertions) or self.insertions[j] != i,
            f"unexpected alias expression use {i}",
        )
        return i - j

    def restore(self, obj):
        # Walk the factored records, not the generator's reference map. In
        # particular "ctors" contains either names or constructor records.
        for k, v in obj.items():
            if k in EXPR:
                obj[k] = self.expr(v)
            elif k in NAME:
                obj[k] = self.name(v)
            elif isinstance(v, dict):
                self.restore(v)
            elif isinstance(v, list):
                for i, item in enumerate(v):
                    if isinstance(item, dict):
                        self.restore(item)
                    elif k in NAME_LIST:
                        v[i] = self.name(item)
        return obj

    def expand(self, records):
        it = iter(records)
        for r in it:
            if r.get("in") != FIRST_NAME + len(self.cuts) or not r.get("str", {}).get(
                "str", ""
            ).startswith(TAG):
                break
            cut = int(r["str"]["str"][len(TAG) :])
            require(
                equivalent(
                    r, {"in": FIRST_NAME + len(self.cuts), "str": {"pre": 0, "str": TAG + str(cut)}}
                ),
                "invalid alias name",
            )
            require(cut > (self.cuts[-1] if self.cuts else FIRST_INDEX), "unordered cuts")
            self.cuts.append(cut)
        else:
            raise ValueError("missing factored records")
        require(self.cuts, "no aliases")
        previous_app = False
        while r is not None:
            j = len(self.insertions)
            if j < len(self.cuts) and self.previous == self.cuts[j]:
                require(previous_app, "alias must name the preceding list application")
                name = FIRST_NAME + j
                last = self.previous + j
                require(equivalent(r, helper(name, last)), f"bad helper {name}")
                require(
                    equivalent(next(it, None), {"const": {"name": name, "us": []}, "ie": last + 1}),
                    f"bad alias constant {name}",
                )
                self.insertions.append(last + 1)
                r = next(it, None)
                require(
                    r is not None
                    and r.get("ie") == last + 2
                    and equivalent(r.get("app", {}).get("arg"), last + 1),
                    f"missing sole application of alias {name}",
                )
                r["app"]["arg"] = last  # substitute its exact definition
                self.consumed += 1
            obj = self.restore(r)
            if "ie" in obj:
                require(obj["ie"] == self.previous + 1, "nonconsecutive expression")
                self.previous += 1
            previous_app = "app" in obj
            yield obj
            r = next(it, None)
        require(self.consumed == len(self.cuts), "missing definitions")


def verify(original, factored):
    a, b = sha256(), sha256()
    with original.open("rb") as source, factored.open("rb") as candidate:
        remaining = PREFIX
        prior = b""
        while remaining:
            block = source.read(min(remaining, 4 << 20))
            other = candidate.read(len(block))
            require(block and block == other, "different prefix")
            require(TAG.encode() not in prior + block, "alias name already in original")
            prior = block[-len(TAG) :]
            remaining -= len(block)
            a.update(block)
            b.update(other)
        require(prior.endswith(b"}\n"), "prefix length mismatch")

        def records():
            for raw in candidate:
                b.update(raw)
                obj = orjson.loads(raw)
                # Forbid duplicate keys or values with ambiguous representations.
                require(line(obj) == raw, "noncanonical factored JSON")
                yield obj

        inverse = Inverse()
        suffix = 0
        for obj in inverse.expand(records()):
            raw = source.readline()
            require(raw and TAG.encode() not in raw, "invalid original record")
            a.update(raw)
            # JSON object order is immaterial. Compare canonical encodings so
            # that booleans and integers never compare equal by coercion.
            if line(obj) != raw:
                require(
                    equivalent(obj, orjson.loads(raw)),
                    f"disagreement at original suffix record {suffix + 1}, near {inverse.previous}",
                )
            suffix += 1
        require(not source.read(1), "candidate truncated")
    require(a.hexdigest() == ORIGINAL, "wrong original export")
    return {
        "original_sha256": a.hexdigest(),
        "factored_sha256": b.hexdigest(),
        "unchanged_prefix_bytes": PREFIX,
        "compared_suffix_records": suffix,
        "expanded_aliases": inverse.consumed,
        "original_cuts": inverse.cuts,
        "structural_equality": True,
    }


def controls():
    n, i = FIRST_NAME, FIRST_INDEX
    body = [
        {"in": n, "str": {"pre": 0, "str": TAG + str(i + 1)}},
        {"app": {"arg": i, "fn": 17}, "ie": i + 1},
        helper(n, i + 1),
        {"const": {"name": n, "us": []}, "ie": i + 2},
        {"app": {"arg": i + 2, "fn": 19}, "ie": i + 3},
        {"thm": {"name": n + 1, "all": [n + 1], "type": 3, "value": i + 3}},
    ]
    expected = [
        body[1],
        {"app": {"arg": i + 1, "fn": 19}, "ie": i + 2},
        {"thm": {"name": n, "all": [n], "type": 3, "value": i + 2}},
    ]

    def check(doc):
        result = list(Inverse().expand(doc))
        require(equivalent(result, expected), "reconstructed term differs")

    raw = orjson.dumps(body)
    check(orjson.loads(raw))
    cases = [
        (0, "str", "pre", False),
        (2, "def", "hints", {"regular": False}),
        (2, "def", "value", i),
        (2, "def", "safety", "unsafe"),
        (2, "def", "type", 3),
        (3, "const", "name", n + 1),
        (4, "app", "arg", i + 1),
        (4, "app", "arg", float(i + 2)),
        (4, "app", "fn", i + 2),
        (5, "thm", "name", n),
        (5, "thm", "value", i + 1),
    ]
    for idx, kind, key, val in cases:
        doc = orjson.loads(raw)
        doc[idx][kind][key] = val
        try:
            check(doc)
        except ValueError:
            continue
        raise ValueError(f"accepted corruption of {kind}.{key}")
    return {"positive_control": True, "rejected_corruptions": len(cases)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, default=ROOT / "exports/catalogue/export.ndjson")
    parser.add_argument("--factored", type=Path, default=ROOT / "factored/catalogue/export.ndjson")
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    result = controls()
    if not args.controls_only:
        result.update(verify(args.original, args.factored))
    print(json.dumps(result, indent=2))
