#!/usr/bin/env python3
"""Verify the exact scope of the catalogue proof substitutions.

This audit operates on the two NDJSON files alone. It permits four new
inline proof expressions, then expands the list abbreviations. It checks
every other record against the pinned export. A kernel must separately
check the new proofs on the exact candidate digest. Requires orjson.
"""

import argparse
from bisect import bisect_right
from hashlib import sha256
from pathlib import Path
import json
import runpy
import orjson

BASE = runpy.run_path(str(Path(__file__).with_name("test-source-catalogue.py")))
ROOT, PREFIX, FIRST, TAG = [BASE[k] for k in ("ROOT", "PREFIX", "FIRST_NAME", "TAG")]
require, equivalent, line = [BASE[k] for k in ("require", "equivalent", "line")]
# Each theorem immediately follows the expression giving its type in the
# original export. All four originally had proof expression 2661.
TARGETS = (
    (1383801, 47974304, "CertificateChecks.KernelMisc.TitsText.allHR"),
    (1401726, 48658630, "CertificateChecks.KernelSpor.T8775.allHR"),
    (1401758, 48711698, "CertificateChecks.KernelSpor.T2925.allHR"),
    (1401776, 48765225, "CertificateChecks.KernelSpor.TMaps.allHR"),
)


def theorem(name, typ, value):
    return {"thm": {"all": [name], "levelParams": [], "name": name, "type": typ, "value": value}}


def references(record, expected, declared_name):
    """Allow only expressions, never a declaration disguised as a proof."""
    require(
        type(record.get("ie")) is int and record["ie"] == expected and len(record) == 2,
        f"expected expression {expected}",
    )
    tag = next(k for k in record if k != "ie")
    obj = record[tag]
    if tag == "app":
        require(set(obj) == {"fn", "arg"}, "bad application")
        return (obj["fn"], obj["arg"])
    if tag in ("lam", "forallE"):
        require(
            set(obj) == {"binderInfo", "body", "name", "type"}
            and obj["binderInfo"] == "default"
            and type(obj["name"]) is int,
            "bad binder",
        )
        return (obj["type"], obj["body"])
    if tag == "const":
        require(
            set(obj) == {"name", "us"}
            and type(obj["name"]) is int
            and obj["name"] != declared_name
            and obj["us"] == [],
            "invalid constant reference",
        )
    elif tag == "natVal":
        require(type(obj) is str and obj.isascii() and obj.isdecimal(), "expected natural number")
    elif tag == "bvar":
        require(type(obj) is int and obj >= 0, "bad variable")
    else:
        raise ValueError(f"unexpected inline expression {tag}")
    return ()


class ProofEraser(BASE["Inverse"]):
    """Remove only isolated expression ranges. Keep alias numbering intact."""

    def __init__(self, targets=TARGETS):
        super().__init__()
        self.targets = targets
        self.intervals = []
        self.changes = []
        self.delta = 0

    def name(self, i):
        return i

    def expr(self, i):
        require(type(i) is int, "invalid expression index")
        adjust = 0
        for lo, hi in self.intervals:
            if i < lo:
                break
            require(i > hi, f"new proof expression {i} escaped")
            adjust += hi - lo + 1
        return i - adjust

    def proof(self, it, target, type_id):
        n, typ, name = target
        shifted_n = n + len(self.cuts)
        first = type_id + 1
        current = type_id
        sinks = {}
        digest = sha256()
        for r in it:
            if "thm" in r:
                break
            current += 1
            for ref in references(r, current, shifted_n):
                require(
                    type(ref) is int and 0 <= ref < current, f"bad proof edge {current} to {ref}"
                )
                self.expr(ref)  # cannot refer to a different replacement proof
                sinks.pop(ref, None)
            sinks[current] = r
            digest.update(line(r))
        else:
            raise ValueError(f"missing theorem {name}")
        require(current >= first, f"empty proof substitution for {name}")
        require(
            equivalent(r, theorem(shifted_n, type_id, current)),
            f"unexpected theorem or changed signature for {name}",
        )
        # Every inserted expression must reach this theorem's new proof root.
        # The shared encoder also emits a reference to Nat.shiftRight in
        # complete-row calculations that never shift mid-row.
        for i, node in sinks.items():
            require(
                i == current or equivalent(node, {"ie": i, "const": {"name": 4045, "us": []}}),
                f"unused proof expression {i}",
            )
        self.intervals.append((first, current))
        self.delta += current - type_id
        self.changes.append(
            dict(
                theorem=name,
                original_name_id=n,
                original_type=typ,
                original_value=2661,
                new_name_id=shifted_n,
                new_type=type_id,
                new_value=current,
                expressions=current - type_id,
                proof_block_sha256=digest.hexdigest(),
                unreferenced_nodes_except_root=len(sinks) - 1,
            )
        )
        # Restore the old body only after checking the complete replacement
        # theorem record above. The final stream comparison confirms that
        # 2661 is exactly the original value.
        r["thm"]["value"] = 2661
        return self.restore(r)

    def remove(self, records):
        it = iter(records)
        for r in it:
            if "in" in r and r.get("str", {}).get("str", "").startswith(TAG):
                self.cuts.append(int(r["str"]["str"][len(TAG) :]))
            idx = r.get("ie")
            yield self.restore(r) if self.intervals else r
            if idx is None or len(self.changes) == len(self.targets):
                continue
            target = self.targets[len(self.changes)]
            expected = target[1] + bisect_right(self.cuts, target[1]) + self.delta
            require(idx <= expected, f"skipped type of {target[2]}")
            if idx == expected:
                yield self.proof(it, target, idx)
        require(len(self.changes) == len(self.targets), "missing designated theorem")


def verify(original, candidate):
    a, b = sha256(), sha256()
    with original.open("rb") as source, candidate.open("rb") as inp:
        remaining, prior = PREFIX, b""
        while remaining:
            x = source.read(min(remaining, 4 << 20))
            y = inp.read(len(x))
            require(x and x == y, "original prefix mismatch")
            require(TAG.encode() not in prior + x, "alias name collision")
            prior = x[-len(TAG) :]
            remaining -= len(x)
            a.update(x)
            b.update(y)

        def records():
            for raw in inp:
                b.update(raw)
                r = orjson.loads(raw)
                require(line(r) == raw, "noncanonical candidate record")
                yield r

        inverse = BASE["Inverse"]()
        eraser = ProofEraser()
        count = 0
        for r in inverse.expand(eraser.remove(records())):
            raw = source.readline()
            require(raw and TAG.encode() not in raw, "invalid original record")
            a.update(raw)
            if line(r) != raw:
                require(
                    equivalent(r, orjson.loads(raw)),
                    f"record {count + 1} differs near original expression {inverse.previous}",
                )
            count += 1
        require(not source.read(1), "candidate truncated")
    require(a.hexdigest() == BASE["ORIGINAL"], "unexpected original export")
    require(inverse.cuts == eraser.cuts, "alias sets differ")
    return dict(
        original_sha256=a.hexdigest(),
        candidate_sha256=b.hexdigest(),
        unchanged_prefix_bytes=PREFIX,
        compared_suffix_records=count,
        expanded_aliases=inverse.consumed,
        inserted_proof_expressions=eraser.delta,
        proof_substitutions=eraser.changes,
        inserted_axioms=0,
        identical_after_alias_expansion_and_four_proof_restorations=True,
        kernel_acceptance_required_separately=True,
    )


def controls():
    sample = [
        {"ie": 4000, "natVal": "0"},
        {"ie": 4001, "bvar": 0},
        {"ie": 4002, "app": {"fn": 4001, "arg": 121}},
        theorem(17, 4000, 4002),
        {"ie": 4003, "app": {"fn": 4000, "arg": 3}},
        theorem(18, 4003, 4003),
    ]
    want = [
        sample[0],
        theorem(17, 4000, 2661),
        {"ie": 4001, "app": {"fn": 4000, "arg": 3}},
        theorem(18, 4001, 4001),
    ]

    def check(doc):
        out = list(ProofEraser([(17, 4000, "test")]).remove(doc))
        require(equivalent(out, want), "synthetic example mismatch")

    encoded = orjson.dumps(sample)
    check(orjson.loads(encoded))
    corruptions = [
        (1, {"ie": 4001, "axiom": {}}),
        (1, {"axiom": {}}),
        (1, {"ie": 4001, "bvar": 0, "def": {}}),
        (1, {"ie": 4001, "const": {"name": 17, "us": []}}),
        (2, {"ie": 4002, "app": {"fn": 4002, "arg": 121}}),
        (3, theorem(17, 3999, 4002)),
        (3, theorem(16, 4000, 4002)),
        (3, theorem(17, 4000, 4001)),
        (5, theorem(18, 4003, 4002)),
        (5, theorem(18, 4003, 4000)),
    ]
    for i, r in corruptions:
        doc = orjson.loads(encoded)
        doc[i] = r
        try:
            check(doc)
        except ValueError:
            continue
        raise ValueError(f"accepted malformed record {r}")
    return dict(
        alias_controls=BASE["controls"](),
        proof_controls=dict(positive_control=True, rejected_corruptions=len(corruptions)),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, default=ROOT / "exports/catalogue/export.ndjson")
    parser.add_argument("--candidate", type=Path, default=ROOT / "steps/catalogue/export.ndjson")
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    result = controls()
    if not args.controls_only:
        result.update(verify(args.original, args.candidate))
    print(json.dumps(result, indent=2))
