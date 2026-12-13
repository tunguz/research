#!/usr/bin/env python3
"""Census of the source imports of the two upstream finite Doro inputs.

Use the pinned Lean executable's own header reader. Include ordinary, public,
meta and 'import all' edges. Collapse duplicate edges for the graph and stop
at the Lean toolchain. No dependency information comes from built objects.

The output lists name one module per line, prerequisites first. The CFSG
package includes both CFSG.* and Certificates.*. The non-Lean file inventory
is conservative because the elaborators can compute file names at run time.

After scanning, run with --coverage to refresh the inventory of local builds.
coverage/closed.txt includes dependencies. Each closed-PACKAGE.txt is its
restriction to that package. PACKAGE-buildable.txt lists unfinished modules
whose external prerequisite closure is complete. PACKAGE-targets.txt lists
the maximal such modules formatted as +NAME:olean for Lake.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".lake/source"
CLASSIFICATION = "CFSG.Statement"
SPORADIC = "CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo"
LIBRARIES = {
    "cfsg": ("CFSG", "Certificates"),
    "TauCeti": ("TauCeti",),
    "mathlib": ("Mathlib",),
    "aesop": ("Aesop",),
    "batteries": ("Batteries",),
    "Cli": ("Cli",),
    "importGraph": ("ImportGraph", "ImportGraphLake"),
    "LeanSearchClient": ("LeanSearchClient",),
    "plausible": ("Plausible",),
    "proofwidgets": ("ProofWidgets",),
    "Qq": ("Qq",),
}
TOOLCHAIN = {"Init", "Lean", "Std", "Lake"}


def parser_batch(paths):
    data = subprocess.check_output(["lean", "--deps-json", *paths], cwd=ROOT)
    rows = json.loads(data)["imports"]
    if len(rows) != len(paths):
        raise SystemExit("Incomplete Lean parser output")
    for path, row in zip(paths, rows):
        if row["errors"] or "result" not in row:
            raise SystemExit(f"Header parse failed for {path}: {row['errors']}")
    return rows


def inventory(cfsg, packages, roots):
    files = {}
    auxiliary = set()
    namespaces = {n.split(".", 1)[0] for n in roots}
    for package, libraries in LIBRARIES.items():
        if package == "cfsg" and namespaces.isdisjoint(libraries):
            continue
        if package == "TauCeti" and namespaces == {"Mathlib"}:
            continue
        base = cfsg if package == "cfsg" else packages / package
        for library in libraries:
            paths = [base / (library + ".lean")] if (base / (library + ".lean")).is_file() else []
            for parent, _, entries in os.walk(base / library):
                for filename in entries:
                    if filename.endswith(".lean"):
                        paths.append(Path(parent, filename))
                    elif package == "cfsg":
                        auxiliary.add(str(Path(parent, filename).relative_to(base)))
            for path in paths:
                name = ".".join(path.relative_to(base).with_suffix("").parts)
                if name in files:
                    raise SystemExit(f"Duplicate source for {name}")
                files[name] = str(path)
    return files, auxiliary


def read_graph(files, jobs):
    names = sorted(files)
    batches = [names[i:i + 384] for i in range(0, len(names), 384)]
    graph, modifiers, modular = {}, {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = pool.map(parser_batch, ([files[n] for n in batch] for batch in batches))
        for i, (batch, rows) in enumerate(zip(batches, results)):
            for name, row in zip(batch, rows):
                if row["result"]["isModule"]:
                    modular.add(name)
                deps = {}
                internal = meta = all_import = 0
                for imp in row["result"]["imports"]:
                    dep = imp["module"].replace("«", "").replace("»", "")
                    if dep.split(".", 1)[0] in TOOLCHAIN:
                        continue
                    deps[sys.intern(dep)] = None
                    internal += not imp["isExported"]
                    meta += imp["isMeta"]
                    all_import += imp["importAll"]
                graph[name] = tuple(deps)
                modifiers[name] = (internal, meta, all_import)
            if (i + 1) % 100 == 0:
                print(f"Parsed {len(graph)}/{len(names)} headers", flush=True)
    return graph, modifiers, modular


def closure(root, graph, extra=()):
    todo, seen = [root, *extra], set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        if name not in graph:
            raise SystemExit(f"Missing source {name} in closure of the requested roots")
        seen.add(name)
        todo.extend(graph[name])
    return seen


def write_list(path, lines):
    with path.open("w") as stream:
        for line in lines:
            stream.write(line + "\n")


def aux_report(reference, cfsg, auxiliary, out):
    pin = next(p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
               if p["name"] == "cfsg")
    paths = subprocess.check_output(["git", "-C", reference, "ls-tree", "-rz", "--name-only",
                                     pin, "--", "CFSG", "Certificates"]).decode().split("\0")
    expected = {p for p in paths if p and not p.endswith(".lean")}
    found = expected & auxiliary
    normalized = Counter(p.casefold() for p in expected)
    collisions = sorted(p for p in expected if normalized[p.casefold()] > 1)
    write_list(out / "data.txt", sorted(expected))
    write_list(out / "missing-data.txt", sorted(expected - auxiliary))
    return {"pin": pin, "expected": len(expected), "present": len(found),
            "bytes_present": sum((cfsg / p).stat().st_size for p in found),
            "case_collisions": collisions}


def completed(lib, graph, modular):
    """Look for a complete Lake result. This is a filesystem check, not a replay."""
    for parent, _, files in os.walk(lib):
        prefix = Path(parent).relative_to(lib).parts
        for filename in files:
            if not filename.endswith(".olean"):
                continue
            stem = filename[:-6]
            name = ".".join((*prefix, stem))
            if name not in graph:
                continue
            parts = [".olean", ".trace"]
            if name in modular:
                parts.extend([".olean.server", ".olean.private"])
            try:
                if all(os.stat(os.path.join(parent, stem + ext)).st_size > 0 for ext in parts):
                    yield name
            except FileNotFoundError:
                continue


def coverage(cfsg, packages, out):
    # Only look inside the chosen build. Never use the regular verification cache.
    graph = {}
    with (out / "imports.jsonl").open() as rows:
        for row in rows:
            name, deps = json.loads(row)
            if name in graph or not all(d in graph for d in deps):
                raise SystemExit(f"Invalid order or duplicate in imports.jsonl at {name}")
            graph[name] = deps
    if not graph:
        raise SystemExit("Empty dependency graph")
    modular = set((out / "modular.txt").read_text().splitlines())
    owners = {lib: pkg for pkg, libs in LIBRARIES.items() for lib in libs}
    package = {n: owners[n.split(".", 1)[0]] for n in graph}
    present = set()
    for pkg in set(package.values()):
        root = cfsg if pkg == "cfsg" else packages / pkg
        present.update(n for n in completed(root / ".lake/build/lib/lean", graph, modular)
                       if package[n] == pkg)

    closed, buildable, direct = set(), set(), set()
    for name, deps in graph.items():
        if all(d in closed for d in deps):
            if name in present:
                closed.add(name)
                continue
            direct.add(name)
        if all(d in closed or (package[d] == package[name] and d in buildable) for d in deps):
            buildable.add(name)
    maxima = buildable - {d for n in buildable for d in graph[n]}

    dest = out / "coverage"
    dest.mkdir(exist_ok=True)
    write_list(dest / "closed.txt", (n for n in graph if n in closed))
    report = {"packages": {}}
    for pkg in LIBRARIES:
        names = [n for n in graph if package[n] == pkg]
        write_list(dest / f"closed-{pkg}.txt", (n for n in names if n in closed))
        write_list(dest / f"{pkg}-buildable.txt", (n for n in names if n in buildable))
        write_list(dest / f"{pkg}-ready.txt", (n for n in names if n in direct))
        write_list(dest / f"{pkg}-targets.txt", (f"+{n}:olean" for n in names if n in maxima))
        report["packages"][pkg] = {
            "required": len(names), "present": len(present.intersection(names)),
            "closed": len(closed.intersection(names)), "directly_ready": len(direct.intersection(names)),
            "buildable": len(buildable.intersection(names)), "maximal": len(maxima.intersection(names)),
        }
    by_root = {"union": set(graph)}
    if CLASSIFICATION in graph and SPORADIC in graph:
        by_root["classification"] = closure(CLASSIFICATION, graph)
        by_root["sporadic"] = closure(SPORADIC, graph)
        by_root["intersection"] = by_root["classification"] & by_root["sporadic"]
    for label, members in by_root.items():
        group = {n for n in members if package[n] == "cfsg"}
        report[label] = {"required": len(members), "present": len(present & members),
                         "closed": len(closed & members), "cfsg_required": len(group),
                         "cfsg_closed": len(closed & group), "cfsg_buildable": len(buildable & group)}
    data = json.dumps(report, indent=2, sort_keys=True)
    (dest / "summary.json").write_text(data + "\n")
    print(data)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cfsg", type=Path, default=BASE / "CFSG")
    ap.add_argument("--packages", type=Path, help="default: <cfsg>/.lake/packages")
    ap.add_argument("--reference", type=Path, default=ROOT / ".lake/packages/cfsg",
                    help="Git checkout containing the pinned CFSG tree for data inventory")
    ap.add_argument("-o", "--out", type=Path, default=BASE / "deps")
    ap.add_argument("-j", "--jobs", type=int, default=3)
    ap.add_argument("--coverage", action="store_true", help="inspect build files using a saved graph")
    ap.add_argument("--root", action="append", help="override the two roots, e.g. Mathlib")
    ap.add_argument("--root-file", type=Path, help="additional roots, one Lean module per line")
    ap.add_argument("--also-default", type=Path, help="write the two-root census to this separate directory")
    args = ap.parse_args()
    cfsg = args.cfsg.resolve()
    packages = (args.packages or cfsg / ".lake/packages").resolve()
    out = args.out
    if args.coverage:
        if args.root or args.root_file or args.also_default:
            ap.error("Choose roots when creating the graph before --coverage")
        coverage(cfsg, packages, out)
        return
    standard = [CLASSIFICATION, SPORADIC]
    roots = list(args.root or standard)
    if args.root_file:
        roots.extend(args.root_file.read_text().split())
    roots = list(dict.fromkeys(roots))
    if args.also_default:
        if args.also_default.resolve() == out.resolve() or not set(standard).issubset(roots):
            ap.error("--also-default needs a different directory and both standard roots")

    files, auxiliary = inventory(cfsg, packages, roots)
    if not set(roots).issubset(files):
        raise SystemExit(f"Missing root sources: {sorted(set(roots) - files.keys())}")
    graph, modifiers, modular = read_graph(files, args.jobs)
    if args.also_default:
        report_graph(standard, graph, modifiers, modular, args.also_default,
                     args.reference, cfsg, auxiliary)
    report_graph(roots, graph, modifiers, modular, out, args.reference, cfsg, auxiliary)


def report_graph(roots, graph, modifiers, modular, out, reference, cfsg, auxiliary):
    union = closure(roots[0], graph, roots[1:])
    groups = {"union": union}
    order = list(TopologicalSorter({n: graph[n] for n in sorted(union)}).static_order())
    if {SPORADIC, CLASSIFICATION}.issubset(roots):
        c = closure(CLASSIFICATION, graph)
        s = closure(SPORADIC, graph)
        # Put the complete sporadic proof first so a prefix can be built alone.
        order = [n for n in order if n in s] + [n for n in order if n not in s]
        groups.update(classification=c, sporadic=s, intersection=c & s)
    depth = {}
    for n in order:
        depth[n] = 1 + max((depth[d] for d in graph[n]), default=0)
    out.mkdir(parents=True, exist_ok=True)
    write_list(out / "imports.jsonl",
               (json.dumps([n, graph[n]], separators=(",", ":")) for n in order))
    write_list(out / "modular.txt", (n for n in order if n in modular))
    summary = {"toolchain": subprocess.check_output(["lean", "--version"], cwd=ROOT,
                                                   text=True).strip(), "roots": roots}
    if "classification" in groups:
        summary["data"] = aux_report(reference, cfsg, auxiliary, out)
    for label, members in groups.items():
        names = [n for n in order if n in members]
        group = [n for n in names if n.split(".", 1)[0] in LIBRARIES["cfsg"]]
        write_list(out / (label + ".txt"), names)
        write_list(out / ("cfsg-" + label + ".txt"), group)
        summary[label] = {
            "modules": len(names), "cfsg_package": len(group),
            "namespaces": dict(sorted(Counter(n.split(".", 1)[0] for n in names).items())),
            "distinct_import_edges": sum(len(graph[n]) for n in names),
            "nonexported_imports": sum(modifiers[n][0] for n in names),
            "meta_imports": sum(modifiers[n][1] for n in names),
            "import_all": sum(modifiers[n][2] for n in names),
            "max_path_modules": max((depth[n] for n in names), default=0),
        }
    report = json.dumps(summary, indent=2, sort_keys=True)
    (out / "summary.json").write_text(report + "\n")
    print(report)


if __name__ == "__main__":
    main()
