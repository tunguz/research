#!/usr/bin/env python3
"""Extract a single theorem with its proof dependencies and replay from scratch.

Run in the cfsg package. Export and reference generation use project oleans.
The audit checks each axiom's full type against this toolchain's Init, and
the named theorem must be present with the specified type and a body.
Each checker starts in a separate process with no project search path. This verifies the proof in
the export. Verifying the source provenance and meanings of all referenced
constants is a separate task.
"""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
import time

try:
    from orjson import loads
except ImportError:
    from json import loads

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / ".lake/source/exports"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
TARGETS = {
    "zstar": ("CFSG.LocalAnalysis.ZStar", "CFSG.ZStar.glauberman_zStar"),
    "odd-order": ("CFSG.FeitThompson.OddOrderTheorem", "CFSG.FeitThompson.isSolvable_of_odd_natCard"),
    "q0": ("DoroPilot.Containment", "Doro.finiteDoro_of_Q0"),
    "catalogue": ("DoroIntegration", "Doro.Imported.finiteDoro_of_catalogue"),
    "sporadic": (
        "CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo",
        "CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds",
    ),
    "classification": ("CFSG.Statement", "CFSG.classification_finite_simple_groups"),
    "full": ("Full", "Doro.Imported.finiteDoro_of_full_cfsg"),
}
CHECKS = {
    "leanchecker": ["--from-export"],
    "leanchecker-paranoid": ["--from-export"],
    "nanoda": [],
    "con-ron": ["--verified", "--jobs=1", "--progress=5000"],
}
DEFAULT = ["leanchecker", "leanchecker-paranoid"]
# Compare the actual mathematical objects, including the laws in both
# structure constructors. Kernel replay handles their generated recursors.
DORO_NAMES = {
    ("Doro", *n.split("."))
    for n in (
        "Loop",
        "Loop.mk",
        "MoufangLoop",
        "MoufangLoop.mk",
        "Loop.toMul",
        "Loop.toOne",
        "MoufangLoop.toLoop",
        "nucleus",
        "commutant",
        "FiniteDoro",
    )
}
DORO_TARGETS = {"q0", "catalogue", "full"}
DORO_DIGEST = "6376324efbc57cdcd5a58f6dfa9db3872df5f4c7c355cc7fdb33dd99bcd8c8c9"


def require(test, msg):
    if not test:
        raise ValueError(msg)


def report(path, result):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    tmp.replace(path)


def nanoda_config(path):
    return {
        "use_stdin": False,
        "export_file_path": str(path),
        "permitted_axioms": sorted(AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "num_threads": 1,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "pp_to_stdout": True,
    }


def scan(stream, target=None, *, definitions=None):
    """Check declaration kinds and names throughout the unmodified NDJSON.

    Expression indices in axiom signatures are resolved to structural forms
    before comparison, independent of the export's numbering. Only the first
    few types need this treatment. No proof body is checked by this scanner.
    """
    if definitions is None:
        definitions = DORO_NAMES
    names = [()]
    levels = [("zero",)]
    offsets = []
    digest = sha256()
    axioms = {}
    doro = {}
    counts = Counter()
    wanted = tuple(target.split(".")) if target else None
    found = None

    # Sparse index into this exact NDJSON. Retain just the few expressions
    # that make up an axiom or statement signature, not all proof terms.
    stride = 1024

    @cache
    def expr(i):
        stream.seek(offsets[i // stride])
        for line in stream:
            e = loads(line)
            if e.get("ie") == i:
                break
        else:
            raise ValueError(f"missing expression {i}")
        if "const" in e:
            c = e["const"]
            return ("const", names[c["name"]], tuple(levels[v] for v in c["us"]))
        if "app" in e:
            a = e["app"]
            return ("app", expr(a["fn"]), expr(a["arg"]))
        if "forallE" in e or "lam" in e:
            op = "forallE" if "forallE" in e else "lam"
            b = e[op]
            return (op, b["binderInfo"], expr(b["type"]), expr(b["body"]))
        if "letE" in e:
            b = e["letE"]
            return ("letE", expr(b["type"]), expr(b["value"]), expr(b["body"]))
        if "proj" in e:
            b = e["proj"]
            return ("proj", names[b["typeName"]], b["idx"], expr(b["struct"]))
        for key in ("natVal", "strVal"):
            if key in e:
                return (key, e[key])
        if "sort" in e:
            return ("sort", levels[e["sort"]])
        if "bvar" in e:
            return ("bvar", e["bvar"])
        raise ValueError("unexpected expression in signature")

    meta = loads(line := next(stream))
    digest.update(line)
    offset = len(line)
    require(meta["meta"]["format"]["version"] == "3.1.0", "unsupported export format")
    for line in stream:
        digest.update(line)
        offset += len(line)
        e = loads(line)
        if "ie" in e:
            require(e["ie"] == counts["expr"], "nonsequential expression")
            if e["ie"] % stride == 0:
                offsets.append(offset - len(line))
            counts["expr"] += 1
        elif "in" in e:
            require(e["in"] == len(names), "nonsequential name")
            if "str" in e:
                n = e["str"]
                names.append((*names[n["pre"]], n["str"]))
            else:
                n = e["num"]
                names.append((*names[n["pre"]], n["i"]))
        elif "il" in e:
            require(e["il"] == len(levels), "nonsequential level")
            if "param" in e:
                levels.append(("param", names[e["param"]]))
            elif "succ" in e:
                levels.append(("succ", levels[e["succ"]]))
            else:
                op = "max" if "max" in e else "imax"
                levels.append((op, *(levels[v] for v in e[op])))
        else:
            require(len(e) == 1, "unexpected declaration shape")
            kind, d = next(iter(e.items()))
            require(
                kind in ("axiom", "inductive", "quot", "thm", "def", "opaque"),
                f"unexpected declaration kind {kind}",
            )
            counts[kind] += 1
            if kind == "inductive":
                for tag in ("types", "ctors"):
                    for decl in d[tag]:
                        name = names[decl["name"]]
                        if name in definitions:
                            require(name not in doro, f"repeated structure {name}")
                            doro[name] = (tag, decl)
                continue
            name = names[d["name"]]
            if name in definitions:
                require(kind == "def" and name not in doro, f"bad definition {name}")
                doro[name] = (kind, d)
            if kind == "axiom":
                ax = next((a for a in AXIOMS if tuple(a.split(".")) == name), None)
                require(
                    ax and ax not in axioms and d["isUnsafe"] is False,
                    f"unexpected, repeated, or unsafe axiom {name}",
                )
                axioms[ax] = d
            if name == wanted:
                require(kind == "thm" and found is None, "target must be a unique theorem")
                require(0 <= d["value"] < counts["expr"], "missing target proof")
                found = d
    require(target is None or found is not None, f"missing target {target}")

    def signature(d):
        return (tuple(names[i] for i in d["levelParams"]), expr(d["type"]))

    statement = compact(signature(found)) if found else None
    signatures = {ax: signature(d) for ax, d in axioms.items()}
    anchors = {}
    for name, (tag, d) in doro.items():
        val = expr(d["value"]) if tag == "def" else None
        anchors[".".join(name)] = sha256(compact((tag, signature(d), val)).encode()).hexdigest()
    expr.cache_clear()
    return {
        "doro_definitions": anchors,
        "format": meta["meta"],
        "sha256": digest.hexdigest(),
        "counts": dict(counts),
        "target": target,
        "theorem_record": found,
        "statement_sha256": sha256(statement.encode()).hexdigest() if found else None,
        "statement": statement,
        "axioms": sorted(axioms),
    }, signatures


def audit(path, theorem, tools, env):
    ref = sp.check_output([tools / "leanexport", "Init", "--", *AXIOMS], env=env)
    reference, signatures = scan(io.BytesIO(ref))
    require(set(signatures) == set(AXIOMS), "incomplete reference")
    with path.open("rb") as stream:
        summary, observed = scan(stream, theorem)
    require(summary["format"] == reference["format"], "different toolchain in export")
    for ax, sig in observed.items():
        require(signatures[ax] == sig, f"changed type of axiom {ax}")
    summary.update(bytes=path.stat().st_size, init_reference_sha256=reference["sha256"])
    return summary


# The forms below are independent of the exported proofs. To get exact
# elaborated binder types for Z* and odd order, compile the mathlib-only
# controls P → True and recover P. No CFSG result or axiom is imported
# as the solution. The other targets have compact explicitly named types.
CONTROLS = """module
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Parity
public section

theorem ExpectedZStar :
    (∀ (G : Type) [Group G] [Fintype G] (t : G), t ≠ 1 → t * t = 1 →
     (∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) →
     ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N) →
    True := fun _ => trivial

theorem ExpectedOdd :
    (∀ (G : Type*) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G) →
    True := fun _ => trivial
"""
REFERENCE = {
    "zstar": ("ExpectedZStar", "a4423fad6f3bdcdcb7f0cbc084e92720604d59c2b381d748d77a05ec09d038c6"),
    "odd-order": ("ExpectedOdd", "ac31431bbb369a9c7815e62531275ec97c9ba914dc2a4d2ba54a6db7a058193d"),
}


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def named(name, levels=()):
    return ("const", name.split("."), levels)


def arrow(domain, codomain):
    return ("forallE", "default", domain, codomain)


def search_path(workspace, env, path_file):
    if path_file:
        paths = path_file.read_text().strip()
    else:
        paths = sp.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], text=True, cwd=workspace, env=env
        ).strip()
    require(paths and all(paths.split(os.pathsep)), "empty entry in LEAN_PATH")
    # Fresh control compilations use a scratch directory as cwd.
    return os.pathsep.join(str(workspace / p) for p in paths.split(os.pathsep))


def expected(key, workspace, tools, env, rebuild=False, path_file=None):
    if key in REFERENCE and not rebuild:
        return REFERENCE[key][1]
    doro = named("Doro.FiniteDoro")
    simple = {
        "catalogue": arrow(
            named("TauCeti.ClassificationStatement", [("zero",)]),
            arrow(named("Doro.Imported.SporadicBound"), doro),
        ),
        "q0": arrow(named("Doro.Q0"), doro),
        "full": doro,
        "sporadic": named("CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo"),
    }
    if key in simple:
        signature = ([], simple[key])
    else:
        if key == "classification":
            source = """module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public theorem ExpectedClassification :
  (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group)) → True := fun _ => trivial
"""
            name = "ExpectedClassification"
        else:
            source = CONTROLS
            name = REFERENCE[key][0]
        search = search_path(workspace, env, path_file)
        OUT.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=OUT) as td:
            tmp = Path(td)
            (tmp / "SourceStatements.lean").write_text(source)
            control_env = {**env, "LEAN_PATH": td + os.pathsep + search}
            sp.run(
                [tools / "lean", "-o", "SourceStatements.olean", "SourceStatements.lean"],
                cwd=tmp,
                env=control_env,
                check=True,
            )
            with (tmp / "expected.ndjson").open("w+b") as f:
                sp.run(
                    [tools / "leanexport", "SourceStatements", "--", name],
                    cwd=tmp,
                    env=control_env,
                    stdout=f,
                    check=True,
                )
                f.seek(0)
                rec, _ = scan(f, name)
        params, typ = loads(rec["statement"])
        require(
            typ[:2] == ["forallE", "default"] and typ[3] == ["const", ["True"], []],
            "bad reference type",
        )
        signature = (params, typ[2])
    digest = sha256(compact(signature).encode()).hexdigest()
    if key in REFERENCE:
        require(digest == REFERENCE[key][1], "independent reference changed")
    return digest


def doro_control(workspace, tools, env, path_file=None):
    # This file only imports Mathlib. Make the same module afresh in a
    # scratch path before any existing DoroPilot library on the search path.
    src = BASE.parent / "DoroPilot/Statement.lean"
    search = search_path(workspace, env, path_file)
    OUT.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=OUT) as td:
        tmp = Path(td)
        (tmp / "DoroPilot").mkdir()
        copy = tmp / "DoroPilot/Statement.lean"
        copy.write_bytes(src.read_bytes())
        control = {**env, "LEAN_PATH": td + os.pathsep + search}
        sp.run(
            [tools / "lean", "-o", "DoroPilot/Statement.olean", "DoroPilot/Statement.lean"],
            cwd=tmp,
            env=control,
            check=True,
        )
        payload = sp.check_output(
            [tools / "leanexport", "DoroPilot.Statement", "--", "Doro.FiniteDoro"], cwd=tmp, env=control
        )
        return payload, sha256(copy.read_bytes()).hexdigest()


def compare_doro(summary, tools, env, rebuild, workspace=BASE, path_file=None):
    actual = summary["doro_definitions"]
    digest = sha256(compact(sorted(actual.items())).encode()).hexdigest()
    require(digest == DORO_DIGEST, "Doro statement or loop definitions changed")
    summary["doro_digest"] = digest
    if not rebuild:
        return
    payload, source_digest = doro_control(workspace, tools, env, path_file)
    reference, _ = scan(io.BytesIO(payload))
    require(
        reference["doro_definitions"] == actual, "exported Doro definitions differ from Statement.lean"
    )
    summary["doro_source_sha256"] = source_digest
    summary["doro_reference_sha256"] = reference["sha256"]


def toolchain():
    tools = Path(sp.check_output(["lean", "--print-prefix"], cwd=BASE, text=True).strip()) / "bin"
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env.update(
        LEAN_ABORT_ON_PANIC="1",
        LEAN_NUM_THREADS="1",
        RAYON_NUM_THREADS="1",
        PATH=str(tools) + os.pathsep + env.get("PATH", ""),
    )
    return tools, env


def run_checker(name, path, log, tools, env):
    dest = log.parent
    cmd = [str(tools / name), *CHECKS[name], str(path)]
    runenv = env
    if name == "nanoda":
        config = log.with_suffix(".json.config")
        report(config, nanoda_config(path))
        cmd = [str(tools / "nanoda_bin"), str(config)]
        # The Tits certificate includes a list more than 500k cells deep.
        runenv = {**env, "RUST_MIN_STACK": str(1 << 30)}
    with log.open("wb") as out:
        status = sp.run(cmd, cwd=dest, env=runenv, stdout=out, stderr=sp.STDOUT)
    return status


def require_acceptance(name, log):
    messages = log.read_text()
    if name in DEFAULT:
        require(
            "Lean default kernel accepts the solution" in messages,
            f"missing acceptance message in {log}",
        )
    if name == "con-ron":
        require(
            re.search(r"con-ron: accepted [1-9]\d* declarations \(--verified\)", messages),
            f"missing verification message in {log}",
        )
    if name == "nanoda":
        require(
            re.search(r"^Checked [1-9]\d* declarations with no errors$", messages, re.M),
            f"missing verification message in {log}",
        )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("target", choices=TARGETS)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--export-only", action="store_true", help="create and audit a fresh export without starting checkers")
    modes.add_argument("--existing", action="store_true", help="reuse NDJSON and redo audit/checks")
    modes.add_argument("--audit-only", action="store_true", help="only scan an existing export")
    ap.add_argument("--workspace", type=Path, default=BASE, help="Lake workspace providing the module")
    ap.add_argument(
        "--lean-path-file",
        type=Path,
        help="explicit LEAN_PATH for both exporter and controls in place of lake env",
    )
    ap.add_argument("--output", type=Path, default=OUT, help="parent of the per-target directory")
    ap.add_argument(
        "--rebuild-reference",
        action="store_true",
        help="regenerate independent mathlib-only references for Z*, odd order, or Doro",
    )
    ap.add_argument("--checkers", nargs="+", choices=CHECKS, default=DEFAULT)
    args = ap.parse_args()
    module, theorem = TARGETS[args.target]
    workspace = args.workspace.resolve()
    dest = args.output.resolve() / args.target
    dest.mkdir(parents=True, exist_ok=True)
    path = dest / "export.ndjson"
    tools, env = toolchain()
    if not (args.existing or args.audit_only):
        require(not path.exists(), f"{path} exists, choose --existing or a new --output")
        search = search_path(workspace, env, args.lean_path_file)
        (dest / "lean_path.txt").write_text(search + "\n")
        tmp = path.with_suffix(".part")
        print("Exporting", theorem, flush=True)
        with tmp.open("xb") as out, (dest / "export.log").open("wb") as err:
            sp.run(
                [tools / "leanexport", module, "--", theorem],
                cwd=workspace,
                env={**env, "LEAN_PATH": search},
                stdout=out,
                stderr=err,
                check=True,
            )
        tmp.replace(path)
    summary = audit(path, theorem, tools, env)
    reference = expected(
        args.target, workspace, tools, env, args.rebuild_reference, args.lean_path_file
    )
    require(summary["statement_sha256"] == reference, f"wrong statement for {theorem}")
    if args.target in DORO_TARGETS:
        compare_doro(summary, tools, env, args.rebuild_reference, workspace, args.lean_path_file)
    summary["statement_verified"] = True
    report(dest / "audit.json", summary)
    print("Export audit", summary["target"], summary["sha256"], summary["axioms"], flush=True)
    if args.audit_only or args.export_only:
        return
    for name in args.checkers:
        log = dest / (name + ".txt")
        record = dest / (name + ".json")
        record.unlink(missing_ok=True)
        print("Replaying", theorem, "with", name, flush=True)
        start = time.monotonic()
        status = run_checker(name, path, log, tools, env)
        status.check_returncode()
        with path.open("rb") as src:
            require(sha256_file(src) == summary["sha256"], "export changed during replay")
        require_acceptance(name, log)
        result = {
            "target": theorem,
            "sha256": summary["sha256"],
            "checker": name,
            "log": log.name,
            "statement_sha256": summary["statement_sha256"],
            "options": CHECKS[name],
            "exit": 0,
            "seconds": round(time.monotonic() - start, 2),
        }
        if name == "nanoda":
            result["config"] = nanoda_config(path)
        report(record, result)
        print("Accepted", result, flush=True)


def sha256_file(src):
    h = sha256()
    while block := src.read(1 << 20):
        h.update(block)
    return h.hexdigest()


if __name__ == "__main__":
    main()
