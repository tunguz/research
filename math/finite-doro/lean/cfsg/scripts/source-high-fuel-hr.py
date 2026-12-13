#!/usr/bin/env python3
"""Test the exact allHR theorem under the two modified checker budgets.

Both executables should have been built with scripts/source-high-fuel*.py.
Use --audit to examine the recorded run. Without --audit, this exports only
the one theorem and independently checks it in a fresh directory. The type
and proof trees match after replacing export-local references by their names.
The input files' hashes identify both exports. Replaying the isolated target
alone leaves verification of the complete catalogue open.
"""

import argparse
import os
import subprocess as sp
from pathlib import Path
from hashlib import sha256
from functools import cache
import json

try:
    from orjson import loads
except ImportError:
    from json import loads
BASE = Path(__file__).resolve().parents[1] / ".lake/source"
FULL = BASE / "exports/catalogue"
PART = BASE / "isolated-hr"
SMALL_SHA256 = "876fd70093bb1dc624d9a45b8705df70dc70198cbfce29299802ff987adb3647"
TARGET = "CertificateChecks.KernelMisc.TitsText.allHR"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(p, expected):
    names = [()]
    levels = [("zero",)]
    lookup = []
    count = 0
    target = tuple(TARGET.split("."))
    found = []
    digest = sha256()
    offset = 0
    with p.open("rb") as stream:
        for row in stream:
            digest.update(row)
            rec = loads(row)
            if "ie" in rec:
                require(count == rec["ie"], "expression sequence")
                if count % 1024 == 0:
                    lookup.append(offset)
                count += 1
            elif "in" in rec:
                require(len(names) == rec["in"], "name sequence")
                atom = rec.get("str") or rec["num"]
                names.append((*names[atom["pre"]], atom.get("str", atom.get("i"))))
            elif "il" in rec:
                require(len(levels) == rec["il"], "level sequence")
                if "succ" in rec:
                    levels.append(("succ", levels[rec["succ"]]))
                else:
                    levels.append(None)
            elif "thm" in rec and names[rec["thm"]["name"]] == target:
                found.append(rec["thm"])
            offset += len(row)
        require(digest.hexdigest() == expected, "file hash mismatch " + str(p))
        require(
            len(found) == 1 and found[0]["levelParams"] == [],
            "missing or duplicate allHR",
        )

        @cache
        def resolve(i):
            stream.seek(lookup[i // 1024])
            for row in stream:
                obj = loads(row)
                if obj.get("ie") == i:
                    break
            else:
                raise ValueError("missing expression")
            if "app" in obj:
                return ("app", resolve(obj["app"]["fn"]), resolve(obj["app"]["arg"]))
            if "const" in obj:
                c = obj["const"]
                u = tuple(levels[r] for r in c["us"])
                require(all(v is not None for v in u), "other universe")
                return ("const", names[c["name"]], u)
            if "natVal" in obj:
                return ("natVal", obj["natVal"])
            raise ValueError(obj)

        return dict(
            sha256=expected,
            record=found[0],
            type=resolve(found[0]["type"]),
            proof=resolve(found[0]["value"]),
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--audit", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    work = (args.out or (PART if args.audit else PART / "reproduction")).resolve()
    source = work / "export.ndjson"
    if not args.audit:
        work.mkdir(parents=True, exist_ok=False)
        tools = (
            Path(sp.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
        )
        env = dict(
            os.environ,
            LEAN_PATH=(FULL / "lean_path.txt").read_text().strip(),
            LEAN_NUM_THREADS="1",
        )
        with source.open("xb") as f:
            sp.run(
                [tools / "leanexport", "DoroIntegration", "--", TARGET],
                env=env,
                stdout=f,
                check=True,
            )
    small = read(source, SMALL_SHA256)
    full = read(
        FULL / "export.ndjson", json.loads((FULL / "audit.json").read_text())["sha256"]
    )
    for key in ("type", "proof"):
        require(full[key] == small[key], "changed " + key)
    print("Matched " + TARGET + " type and body", small["proof"], flush=True)
    facts = dict(target=TARGET, small=small, full=full)
    if not args.audit:
        (work / "comparison.json").write_text(json.dumps(facts, indent=2) + "\n")
    require(
        json.loads((work / "comparison.json").read_text())
        == json.loads(json.dumps(facts)),
        "comparison mismatch",
    )
    for folder, filename, code, verdict in [
        (
            "high-fuel",
            "run.log",
            3,
            "fuel exhausted: defeq loop [at thm " + TARGET + ", fold position 480]",
        ),
        (
            "high-fuel2",
            "run2.log",
            0,
            "con-ron: accepted 479 declarations (--verified)",
        ),
    ]:
        inputs = json.loads((BASE / folder / "inputs.json").read_text())
        binary = BASE / folder / "con-ron/target/release/con-ron"
        require(
            sha256(binary.read_bytes()).hexdigest() == inputs["executable_sha256"],
            "changed binary",
        )
        log = work / filename
        if not args.audit:
            with log.open("xb") as f:
                result = sp.run(
                    [binary, "--verified", "--jobs=1", "--progress=100", source],
                    stdout=f,
                    stderr=sp.STDOUT,
                )
                require(result.returncode == code, "unexpected checker exit")
        data = log.read_text()
        require(verdict in data, "missing result for " + folder)
        if code == 0:
            require("check done: 426/426" in data, "incomplete checks")
        print(folder, verdict, flush=True)


if __name__ == "__main__":
    main()
