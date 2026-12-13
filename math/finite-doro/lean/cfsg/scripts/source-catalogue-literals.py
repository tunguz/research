#!/usr/bin/env python3
"""Expand four text literals to the existing, factored String.ofList terms.

Use the pinned output from source-catalogue-steps.py. Move the four closed
list-expression blocks and their DoroTail definitions earlier so that the
literal expansions can share them. The four 'chars' definitions still use
the same blocks. Check with test-catalogue-literals.py before relying on it.
"""

from pathlib import Path
import argparse
import json
import runpy
import orjson

OLD = runpy.run_path(str(Path(__file__).with_name("source-catalogue.py")))
require, file_hash = OLD["require"], OLD["file_hash"]
BASE = OLD["BASE"]
STEPS = BASE / "steps/catalogue/export.ndjson"
STEP_DIGEST = "5f3399059e08905c14c62937ec3430b53e9c3cc32e33737b1ca9b715fd52da83"
PREFIX = 2651261285
# First and last expression ID, start and stop byte offsets, literal ID.
BLOCKS = [
    (47431297, 47936853, 2687159888, 2713976173, 46881757),
    (48956666, 49167318, 2793117899, 2804288918, 48956096),
    (49380391, 49433057, 2815648567, 2818441972, 48956123),
    (49487272, 49539938, 2821317826, 2824111231, 48956159),
]
LITERALS = {i: hi for lo, hi, a, b, i in BLOCKS}
NAMES = OLD["NAME_IDS"] | {"param"}
EXPRS = OLD["EXPR_IDS"]


def expr(i):
    if i < 46881757:
        return i
    move = 46881757
    for lo, hi, *_ in BLOCKS:
        if lo <= i <= hi:
            return move + i - lo
        move += hi - lo + 1
    return i + sum(hi - lo + 1 for lo, hi, *_ in BLOCKS if i < lo)


def name(i):
    if 1382804 <= i < 1382986:
        return 1356602 + i - 1382804
    if 1356602 <= i < 1382804:
        return i + 182
    return i


def renumber(obj, key=""):
    if isinstance(obj, dict):
        return {k: renumber(v, k) for k, v in obj.items()}
    if isinstance(obj, list):
        return [renumber(v, key) for v in obj]
    if type(obj) is int and obj >= 1356602:
        if key in NAMES:
            return name(obj)
        if key in EXPRS:
            return expr(obj)
        require(key == "i", f"unrecognized field {key}")
    return obj


def generate(out):
    require(file_hash(STEPS) == STEP_DIGEST, "steps input changed")
    out.mkdir(parents=True, exist_ok=True)
    dest, tmp = out / "export.ndjson", out / "export.part"
    require(not dest.exists(), "choose a fresh output directory")
    last, last_name = 46881756, 1356601
    replacements = []
    ranges = [(a, b) for _, _, a, b, _ in BLOCKS]
    ranges += list(
        zip(
            [PREFIX] + [b for _, _, _, b, _ in BLOCKS],
            [a for _, _, a, _, _ in BLOCKS] + [STEPS.stat().st_size],
        )
    )
    with STEPS.open("rb") as f, tmp.open("xb") as g:
        left = PREFIX
        while left:
            buf = f.read(min(left, 1 << 23))
            require(buf, "short prefix")
            g.write(buf)
            left -= len(buf)
        for start, stop in ranges:
            f.seek(start)
            pos = start
            while pos < stop:
                raw = f.readline()
                pos += len(raw)
                record = orjson.loads(raw)
                i = record.get("ie")
                if i in LITERALS:
                    replacements.append(
                        dict(
                            original_expr=i,
                            expanded_expr=expr(i),
                            chars=expr(LITERALS[i]),
                            length=len(record["strVal"]),
                        )
                    )
                    record = {"ie": i, "app": {"fn": 98991, "arg": LITERALS[i]}}
                new = renumber(record)
                if i is not None:
                    last += 1
                    require(new["ie"] == last, f"nonconsecutive expr at {i}")
                elif "in" in record:
                    last_name += 1
                    require(new["in"] == last_name, "nonconsecutive name")
                g.write(orjson.dumps(new) + b"\n")
            require(pos == stop, "partial record")
    require(len(replacements) == 4, "missing literal")
    tmp.replace(dest)
    result = dict(
        source_sha256=OLD["ORIGINAL"],
        steps_sha256=STEP_DIGEST,
        sha256=file_hash(dest),
        bytes=dest.stat().st_size,
        literals=replacements,
    )
    (out / "factor.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=BASE / "literals/catalogue")
    generate(ap.parse_args().out)
