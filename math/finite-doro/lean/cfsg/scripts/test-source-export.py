#!/usr/bin/env python3
"""Run small positive and negative controls for source-export.py.

Uses the pinned checker binaries and imports of DoroPilot/Statement.lean.
Does not require the large CFSG exports or any CFSG proofs. The optional
--references also re-elaborates the Z* and odd-order signatures in mathlib.
"""

import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess as sp

spec = importlib.util.spec_from_file_location(
    "source_export", Path(__file__).with_name("source-export.py")
)
se = importlib.util.module_from_spec(spec)
spec.loader.exec_module(se)


def rejects(label, action, message):
    try:
        action()
    except ValueError as exc:
        if message not in str(exc):
            raise
    else:
        raise RuntimeError(f"unexpected acceptance of {label}")
    print("Audit rejects", label, flush=True)


def malformed_cases(out, tools, env):
    good = out / "positive.ndjson"
    source = sp.check_output([tools / "leanexport", "Init", "--", "Eq.symm", *se.AXIOMS], env=env)
    good.write_bytes(source)
    control = se.audit(good, "Eq.symm", tools, env)
    se.require(control["axioms"] == sorted(se.AXIOMS), "incomplete positive control")
    rejects(
        "missing target", lambda: se.audit(good, "Eq.someMissingTheorem", tools, env), "missing target"
    )
    for case in ("extra-axiom", "wrong-axiom-type", "invalid-proof"):
        rows = [json.loads(line) for line in source.splitlines()]
        theorem = next(row["thm"] for row in rows if row.get("thm") == control["theorem_record"])
        if case == "extra-axiom":
            rows.append(
                {
                    "axiom": {
                        "isUnsafe": False,
                        **{k: theorem[k] for k in ("levelParams", "name", "type")},
                    }
                }
            )
        elif case == "wrong-axiom-type":
            next(row["axiom"] for row in rows if "axiom" in row)["type"] = theorem["type"]
        else:
            theorem["value"] = theorem["type"]
        path = out / (case + ".ndjson")
        path.write_bytes(b"".join((se.compact(row) + "\n").encode() for row in rows))

        def audit():
            return se.audit(path, "Eq.symm", tools, env)

        if case == "extra-axiom":
            rejects("extra axiom", audit, "unexpected, repeated")
        elif case == "wrong-axiom-type":
            rejects("axiom type change", audit, "changed type of axiom")
        else:
            bad = audit()
            se.require(bad["statement_sha256"] == control["statement_sha256"], "changed statement")
            print("Malformed proof has unchanged statement", bad["statement_sha256"], flush=True)
    return good, out / "invalid-proof.ndjson"


def check_doro(out, workspace, tools, env, path_file):
    source, _ = se.doro_control(workspace, tools, env, path_file)
    (out / "DoroStatement.ndjson").write_bytes(source)
    summary, _ = se.scan(io.BytesIO(source))
    se.compare_doro(summary, tools, env, False)
    print("Doro definitions match", summary["doro_digest"], flush=True)
    rows = [json.loads(line) for line in source.splitlines()]
    # leanexport places the requested definition last in this single-target file.
    decl = rows[-1]["def"]
    n = next(r for r in rows if r.get("in") == decl["name"])
    se.require(n["str"]["str"] == "FiniteDoro", "unexpected final declaration")
    decl["value"] = decl["type"]
    changed = out / "changed-doro.ndjson"
    changed.write_bytes(b"".join((se.compact(row) + "\n").encode() for row in rows))
    with changed.open("rb") as stream:
        modified, _ = se.scan(stream)
    rejects(
        "Doro.FiniteDoro body change",
        lambda: se.compare_doro(modified, tools, env, False),
        "Doro statement",
    )


def check_proofs(out, tools, env, good, bad):
    expected = {
        "leanchecker": "declaration type mismatch, 'Eq.symm'",
        "leanchecker-paranoid": "declaration type mismatch, 'Eq.symm'",
        "con-ron": "type mismatch in declaration [at thm Eq.symm",
        "nanoda": "assertion failed: self.def_eq",
    }
    for name in se.CHECKS:
        for path in (good, bad):
            log = out / f"{name}-{path.stem}.log"
            status = se.run_checker(name, path, log, tools, env)
            if path == good:
                status.check_returncode()
                se.require_acceptance(name, log)
            else:
                se.require(
                    status.returncode != 0 and expected[name] in log.read_text(),
                    f"expected proof rejection in {log}",
                )
            print(name, path.stem, "exit", status.returncode, "log", log.name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=se.OUT / "controls")
    parser.add_argument("--workspace", type=Path, default=se.BASE)
    parser.add_argument("--lean-path-file", type=Path)
    parser.add_argument("--references", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve()
    workspace = args.workspace.resolve()
    out.mkdir(parents=True, exist_ok=True)
    tools, env = se.toolchain()
    binaries = ["lean", "leanexport", *("nanoda_bin" if n == "nanoda" else n for n in se.CHECKS)]
    se.report(
        out / "toolchain.json",
        {
            "bin": str(tools),
            "version": sp.check_output([tools / "lean", "--version"], text=True).strip(),
            "sha256": {n: hashlib.sha256((tools / n).read_bytes()).hexdigest() for n in binaries},
        },
    )
    good, bad = malformed_cases(out, tools, env)
    check_proofs(out, tools, env, good, bad)
    check_doro(out, workspace, tools, env, args.lean_path_file)
    if args.references:
        for label in se.REFERENCE:
            digest = se.expected(label, workspace, tools, env, True, args.lean_path_file)
            print("Reference matches", label, digest, flush=True)
    print("All controls passed")


if __name__ == "__main__":
    main()
