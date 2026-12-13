#!/usr/bin/env python3
"""Validate a clean-build progress snapshot without reading exported proof terms.

Run in cfsg with --out pointing to a new evidence folder. The six early
replays have only the Lean installation as their base. The standalone Doro
replay has an additional base of freshly built mathlib and support modules.
The completed checkpoint prefix is verified against its ordered plan, logs
and inputs. Use --objects to recompute the object hashes while the driver
is working on a later group. No partial replay contributes to any total.
"""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from datetime import datetime
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

SCRIPTS = Path(__file__).resolve().parent
EVIDENCE = runpy.run_path(str(SCRIPTS / "source-evidence.py"))
RUN = EVIDENCE["RUN"]
BASE, LOG, GRAPH = RUN["BASE"], RUN["LOG"], RUN["DEPS"]
require, digest = EVIDENCE["require"], RUN["digest"]
FIELDS = EVIDENCE["FIELDS"]
INITIAL = SCRIPTS.parent / "source-checks-2026-12-11"


def stamp(ts=None):
    t = datetime.now() if ts is None else datetime.fromtimestamp(ts)
    return t.astimezone().isoformat(timespec="seconds")


def inventory(out):
    # Isolate the coverage files from any census in progress.
    with TemporaryDirectory(dir=out) as tmp:
        stage = Path(tmp)
        for f in ["imports.jsonl", "modular.txt"]:
            (stage / f).symlink_to(GRAPH / f)
        with redirect_stdout(StringIO()):
            up = RUN["UP"].resolve()
            RUN["NS"]["coverage"](up, up / ".lake/packages", stage)
        folder = stage / "coverage"
        return (json.loads((folder / "summary.json").read_text()),
                set((folder / "closed.txt").read_text().splitlines()))


def standalone(out, version):
    work = BASE / "standalone"
    log = work / "replay.tsv"
    lines = log.read_text().splitlines()
    expected = set((work / "modules.txt").read_text().splitlines())
    require(expected == {n for n in (BASE / "local/modules.txt").read_text().splitlines()
                         if n.startswith("DoroPilot.")}, "Wrong standalone selection")
    require(lines.count("VERSION\t" + version) == 1 and
            lines.count("SOURCE_TREE\t" + str(BASE.resolve())) == 1,
            "Wrong standalone version or tree")
    require(lines[-1].startswith("SUCCESS\t") and lines.count(f"DONE\t{len(expected)}") == 1,
            "Incomplete standalone replay")
    rows = [line.split("\t") for line in lines]
    plan = [(r[1], Path(r[2]).resolve(strict=True)) for r in rows if r[0] == "PLAN"]
    require(len(plan) == len(expected) and {n for n, _ in plan} == expected,
            "Incomplete standalone plan")
    for name, path in plan:
        part = Path(name.replace(".", "/"))
        require(path == work / "lib/lean" / part.with_suffix(".olean"), name)
        rel = part.with_suffix(".lean")
        require(digest(work / rel) == digest(SCRIPTS.parent.parent / rel),
                f"Standalone source changed: {name}")
    checked = [r for r in rows if r[0] == "OK"]
    require(Counter(r[1] for r in checked) == Counter(expected), "Incomplete standalone checks")
    summary = {k: int(v) for k, v in (e.split("=") for e in rows[-1][1:])}
    require(summary["modules"] == len(expected) and all(
        summary[k] == sum(int(r[i+2]) for r in checked) for i, k in enumerate(FIELDS)),
        "Wrong standalone summary")
    [origin] = [r for r in rows if r[0] == "ORIGIN"]
    count = {n: int(v) for n, v in (item.split("=") for item in origin[3:])}
    [base] = [r for r in rows if r[0] == "BASE"]
    require(sum(count.values()) == int(base[1]) and int(origin[1]) > 0, "Wrong standalone base")
    support = {k: v for k, v in count.items() if k not in RUN["NS"]["TOOLCHAIN"]}
    graph = json.loads((GRAPH / "summary.json").read_text())["union"]["namespaces"]
    require(support == {k: v for k, v in graph.items() if k not in ("TauCeti", "CFSG", "Certificates")},
            "Unexpected standalone imports")
    audits = [r[1:] for r in rows if r[0] == "AUDIT"]
    require(len(audits) == 2 and {r[0] for r in audits} ==
            {"Doro.finiteDoro_of_Q0", "Doro.finiteDoro_of_cfsg"}, "Missing standalone audit")
    for _, reached, axioms in audits:
        require(int(reached) > 0 and set(axioms.removeprefix("#[").removesuffix("]").split(", ")) ==
                {"propext", "Quot.sound", "Classical.choice"}, "Unexpected standalone axiom")
    (out / "standalone.tsv").write_text("".join(
        line + "\n" for line in lines if line.partition("\t")[0] not in
        {"LEAN_PATH", "SOURCE_TREE", "PLAN"}))
    return dict(summary=summary, completed=stamp(log.stat().st_mtime), full_log_sha256=digest(log),
                trusted_imports=count, theorem_audits=audits, sources_match_workspace=True)


def checkpoint_prefix(graph, closed, version, objects):
    """Only count the contiguous chain. Check every selected module and receipt."""
    modular = set((GRAPH / "modular.txt").read_text().splitlines())
    key = "".join(digest(p) for p in [BASE / "checkout.ok", RUN["UP"] / "lake-manifest.json",
                  RUN["UP"] / "lean-toolchain", SCRIPTS / "source-replay.py",
                  SCRIPTS / "SourceReplay.lean", GRAPH / "imports.jsonl", GRAPH / "modular.txt"])
    rows, checks = {}, {}
    groups = RUN["partition"](graph, 2400)
    for label, names in groups:
        path = RUN["CHECKS"] / label
        marker = path / "replayed.json"
        if not marker.exists():
            break
        record = json.loads(marker.read_text())
        listing = path / "names.txt"
        require(listing.read_text().splitlines() == names, f"Wrong batch for {label}")
        key = sha256((key + digest(listing)).encode()).hexdigest()
        require(record["key"] == key and record["count"] == len(names) and
                record["objects"], f"Wrong checkpoint or predecessor for {label}")
        if objects:
            require(record["objects"] == RUN["artifacts"](names, modular), f"Objects changed: {label}")
        key = sha256((key + record["objects"]).encode()).hexdigest()
        require(key == record["chain"], f"Invalid chain at {label}")
        log = path / "replay.tsv"
        verified, receipt = EVIDENCE["replay"](log, relative=(label != "support"))
        lines = log.read_text().splitlines()
        require(lines[-1] == record["summary"] and receipt["log_sha256"] == record["log"]
                and receipt["lean"] == version, f"Wrong receipt at {label}")
        require(set(names) == verified.keys() and verified.keys() <= closed,
                f"Wrong replay selection at {label}")
        [base] = [r for r in lines if r.startswith("BASE\t")]
        [origin] = [r for r in lines if r.startswith("ORIGIN\t")]
        counts = dict(item.split("=") for item in origin.split("\t")[3:])
        require(sum(map(int, counts.values())) == int(base.split("\t")[1]), f"Wrong base at {label}")
        pub = [r for r in lines if r.startswith("PUBLIC_BASE\t")]
        require(len(pub) <= 1 and (not pub or sum(map(int, pub[0].split("\t")[1:])) ==
                int(base.split("\t")[1])), f"Wrong interface counts at {label}")
        require(not (rows.keys() & verified.keys()), "Overlapping checkpoints")
        rows.update(verified)
        checks[label] = dict(receipt, chain=key, objects=record["objects"],
                             public_interfaces=bool(pub), completed=stamp(marker.stat().st_mtime))
    return rows, checks, len(groups)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--objects", action="store_true", help="rehash completed checkpoint artifacts")
    args = ap.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    start = stamp()
    initial = json.loads((INITIAL / "results.json").read_text())
    require((LOG / "initial-oleans").read_text().split() == ["0", "0"], "Initial artifacts")
    require((BASE / "checkout.ok").read_text().strip() == initial["source_tree"], "Wrong pin")
    prior = INITIAL / "targets.txt"
    require(digest(prior) == initial["targets_sha256"], "Prior targets changed")
    old = set(prior.read_text().splitlines())
    records, receipts = {}, {}
    for path in [*initial["source_replays"], "logs/early-replay.tsv"]:
        log = BASE / path
        modules, receipt = EVIDENCE["replay"](log)
        if path in initial["source_replays"]:
            require(receipt["log_sha256"] == initial["source_replays"][path]["log_sha256"],
                    f"Prior log changed: {path}")
        else:
            require(records.keys() == old, "Prior aggregate mismatch")
        for name, counts in modules.items():
            require(name not in records or records[name][:4] == counts[:4], f"Mismatch: {name}")
            records[name] = counts
        receipts[path] = dict(receipt, completed=stamp(log.stat().st_mtime))
    [version] = {r["lean"] for r in receipts.values()}
    pilot = standalone(out, version)
    build, closed = inventory(out)
    graph = dict(json.loads(row) for row in (GRAPH / "imports.jsonl").read_text().splitlines())
    for name, imports in graph.items():
        if name in records:
            require(records.keys() >= set(imports), f"Missing import of {name}")
    roots = {}
    for target in ("classification", "sporadic", "union"):
        need = set((GRAPH / (target + ".txt")).read_text().splitlines())
        replayed = records.keys() & need
        require(replayed <= closed, f"Missing product in {target}")
        require(len(need) == build[target]["required"] and
                len(need & closed) == build[target]["closed"], f"Inventory mismatch for {target}")
        roots[target] = dict(required=len(need), built=len(need & closed), replayed=len(replayed),
                             replayed_cfsg=sum(RUN["pkg"](n) == "cfsg" for n in replayed))
    delta = records.keys() - old
    targets = "".join(n + "\n" for n in sorted(records))
    (out / "additional-targets.txt").write_text("".join(n + "\n" for n in sorted(delta)))
    (out / "early.tsv").write_text("".join(
        line + "\n" for line in (LOG / "early-replay.tsv").read_text().splitlines()
        if line.partition("\t")[0] not in {"LEAN_PATH", "SOURCE_TREE", "PLAN"}))

    def totals(names, source=records):
        return dict(modules=len(names), **{k: sum(source[n][i] for n in names)
                                          for i, k in enumerate(FIELDS[:4])})

    job = json.loads((BASE / "process.json").read_text())
    status = dict(running=RUN["identity"](job["pid"]) == job["started"],
                  last_event=(LOG / "driver.log").read_text().splitlines()[-1].replace(
                      str(SCRIPTS.parent) + "/", ""),
                  recorded_stages=sorted(f.parent.name for f in RUN["CHECKS"].glob("*/replayed.json")),
                  final_record_exists=(BASE / "finished.json").exists())
    report = dict(started=start, as_of=stamp(), source_tree=initial["source_tree"],
                  inventory=build, coverage=roots, six_early_replays=receipts,
                  early_replay_union=totals(records), change_since_first_five=totals(delta),
                  outside_graph=sorted(records.keys() - need), initial_targets_sha256=digest(prior),
                  combined_targets_sha256=sha256(targets.encode()).hexdigest(),
                  standalone_conditional=pilot, driver_status=status)
    # Only a completed support checkpoint is closed under all non-toolchain
    # dependencies. Do not merge the partial, public-interface or local logs.
    support = RUN["CHECKS"] / "support"
    if (support / "replayed.json").is_file():
        checkpoint = json.loads((support / "replayed.json").read_text())
        extra, receipt = EVIDENCE["replay"](support / "replay.tsv")
        expected = {n for n in need if RUN["pkg"](n) not in ("cfsg", "TauCeti")}
        require(expected == extra.keys() and expected <= closed, "Missing support modules")
        require(receipt["log_sha256"] == checkpoint["log"] and receipt["lean"] == version and
                len(expected) == checkpoint["count"], "Support receipt mismatch")
        require(all(extra[n][:4] == records[n][:4] for n in records.keys() & expected),
                "Different counts on overlapping modules")
        combined = {**records, **extra}
        report["support_checkpoint"] = dict(receipt, chain=checkpoint["chain"],
                                             completed=stamp((support/"replayed.json").stat().st_mtime))
        report["including_support"] = dict(
            totals=totals(combined, combined),
            coverage={target: len(combined.keys() & set((GRAPH/(target+".txt")).read_text().splitlines()))
                      for target in ("classification", "sporadic", "union")})
        print("Including support", report["including_support"])
    rows, stages, count = checkpoint_prefix(graph, closed, version, args.objects)
    require(all(rows[n][:4] == records[n][:4] for n in rows.keys() & records.keys()),
            "Disagreement on overlapping checkpoints")
    all_replays = {**records, **rows}
    covered = need & all_replays.keys()
    if "TauCeti-spin" in stages:
        lines = (RUN["CHECKS"] / "TauCeti-spin/replay.tsv").read_text().splitlines()
        (out / "TauCeti-spin.tsv").write_text("".join(
            line + "\n" for line in lines if line.partition("\t")[0]
            not in {"LEAN_PATH", "SOURCE_TREE", "PLAN"}))
    report["scheduled"] = dict(checkpoints=stages, planned=count, objects_rehashed=args.objects,
                               totals=totals(rows, rows))
    report["combined"] = dict(
        required_replayed=totals(covered, all_replays),
        including_extras=totals(all_replays, all_replays),
        required_by_package=Counter(map(RUN["pkg"], covered)),
        coverage={target: len(covered & set((GRAPH / (target + ".txt")).read_text().splitlines()))
                  for target in ("classification", "sporadic", "union")})
    print("Combined", report["combined"])
    RUN["write"](out / "progress.json", report)
    print(report["as_of"], roots, totals(records), status)


if __name__ == "__main__":
    main()
