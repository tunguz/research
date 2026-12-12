#!/usr/bin/env python3
"""Validate the 35-entry audit, replay-file pins and Real-5 fractional upper witness."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECORD_FILES = ("universal_rigidity_projective.json", "games_families_deviation.json", "libraries.json")
AUDITED_ROW_FIELDS = ("id", "section", "round", "title", "claim_label", "state_scope", "povm_scope",
                      "field", "rational_bounds", "statement_summary", "replay_cmd", "pinned_files")
AUDITED_ROWS_SHA256 = "e179aa08a9b001a269c4e87c9222acc06b710bd2b9774d99cd1054f6da20d7a2"
EXPECTED = {f"THM-{family}{i:02}" for family, size in (
    ("U", 8), ("G", 6), ("R", 4), ("F", 4), ("L", 8), ("N", 1), ("P", 4)
) for i in range(1, size+1)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def relative_path(path):
    result = (ROOT / path).resolve()
    require(not Path(path).is_absolute() and ROOT in result.parents, f"outside project: {path}")
    return result


def check_records():
    records = {}
    for name in RECORD_FILES:
        for row in read(HERE / name):
            ident = row["id"]
            require(ident in EXPECTED and ident not in records, f"unexpected or duplicate ID {ident}")
            require(row["status"] in ("verified", "corrected", "qualified"), f"{ident}: status")
            for field in ("claim", "checks"):
                require(isinstance(row[field], str) and row[field].strip(), f"{ident}: missing {field}")
            if row["status"] != "verified":
                require(isinstance(row["correction"], str) and row["correction"].strip(),
                        f"{ident}: record needs a qualification or correction")
            evidence = row["evidence"]
            require(isinstance(evidence, list) and evidence and len(set(evidence)) == len(evidence),
                    f"{ident}: missing or repeated evidence")
            for reference in evidence:
                name, separator, number = reference.rpartition(":")
                path = relative_path(name if separator else reference)
                require(path.is_file(), f"{ident}: missing evidence {reference}")
                if separator:
                    require(number.isdigit() and 0 < int(number) <= len(path.read_bytes().splitlines()),
                            f"{ident}: invalid evidence line {reference}")
            records[ident] = row
    require(set(records) == EXPECTED, f"missing audit entries: {sorted(EXPECTED - records.keys())}")
    return records


def check_metadata(rows):
    projection = [{key: row[key] for key in AUDITED_ROW_FIELDS} for row in sorted(rows, key=lambda r: r["id"])]
    canonical = json.dumps(projection, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    digest = sha256(canonical.encode("utf-8")).hexdigest()
    require(digest == AUDITED_ROWS_SHA256, f"audited theorem metadata mismatch: {digest}")


def check_pins():
    registry = read(ROOT / "round11/lit_and_paper/certs/theorem_registry_r11.json")
    rows = registry["theorems"]
    require(registry["theorem_count"] == len(rows) == len(EXPECTED)
            and {r["id"] for r in rows} == EXPECTED, "registry and audit IDs differ")
    check_metadata(rows)
    # The 141 pinned files are untouched by this deliberate scope regression.
    altered = [dict(rows[0], statement_summary="All choices of Alice and all states."), *rows[1:]]
    try:
        check_metadata(altered)
    except ValueError as err:
        require(str(err).startswith("audited theorem metadata mismatch:"), "unexpected negative-control failure")
    else:
        raise RuntimeError("theorem scope tamper escaped the metadata check")
    manifests, digests = {}, {}
    refs = 0
    for row in rows:
        seen = set()
        for pin in row["pinned_files"]:
            rel = pin["path"]
            require(rel not in seen, f'{row["id"]}: repeated pin {rel}')
            seen.add(rel)
            path = relative_path(rel)
            manifest = relative_path(pin["manifest"])
            require(manifest.name == "SHA256SUMS" and pin["manifest"] in registry["frozen_manifests"],
                    f"{rel}: unknown source manifest")
            if manifest not in manifests:
                entries = {}
                for line in manifest.read_text().splitlines():
                    digest, filename = line.split(None, 1)
                    key = manifest.parent / filename
                    require(key not in entries, f"{manifest}: duplicate path {filename}")
                    entries[key] = digest
                manifests[manifest] = entries
            if path not in digests:
                data = path.read_bytes()
                digests[path] = (len(data), sha256(data).hexdigest())
            size, digest = digests[path]
            require(pin["bytes"] == size and pin["sha256"] == digest
                    and manifests[manifest].get(path) == digest,
                    f'{row["id"]}: file or manifest differs for {rel}')
            refs += 1
        require(seen, f'{row["id"]}: no pinned evidence')
    require(refs == 141, f"expected 141 file references, found {refs}")
    return refs, len(digests)


def real5_fractional_upper():
    """Construct a full-word fractional cover at I/3 from exact real POVMs."""
    game = read(ROOT / "followup/real-analogue-game.json")

    def canonical(v):
        return tuple(-x for x in v) if next(x for x in v if x) < 0 else tuple(v)

    def setting(effects):
        return frozenset((canonical(e["vector"]), Fraction(*e["weight"])) for e in effects)

    def complete(measurement):
        return (all(w > 0 for _, w in measurement)
                and all(sum(w*v[i]*v[j] for v, w in measurement) == int(i == j)
                        for i, j in product(range(3), repeat=2)))

    def orbit(measurement):
        return frozenset(frozenset((canonical([s[i]*v[p[i]] for i in range(3)]), w)
                                   for v, w in measurement)
                         for p in permutations(range(3)) for s in product((-1,1), repeat=3))

    alice = [setting(e) for e in game["alice"]]
    coordinate = frozenset((tuple(int(i == j) for i in range(3)), Fraction(1)) for j in range(3))
    rows = ((1,2,2), (2,1,-2), (2,-2,1))
    signed = {frozenset((canonical((x,s*y,t*z)), Fraction(1,9)) for x,y,z in rows)
              for s,t in product((-1,1), repeat=2)}
    require(len(alice) == 5 and set(alice) == {coordinate} | signed, "unexpected Real-5 projectors")
    bob = [setting(e) for e in game["bob"]]
    for m in alice + bob:
        require(complete(m), "incomplete Real-5 measurement")
    orbits = set(map(orbit, bob))
    # The six-element ONB orbit and three-element ONB orbit receive weight
    # one per setting. Each of the three eight-outcome POVMs receives one half.
    types = sorted((len(next(iter(o))), len(o)) for o in orbits)
    require(types == [(3,3), (3,6), (8,3)], "Real-5 signed-permutation orbits")
    weights = {m: Fraction(1, 2) if len(m) == 8 else Fraction(1) for o in orbits for m in o}
    words = list(product(*[tuple(v for v, _ in m) for m in alice]))
    covers = [Fraction(0)] * len(words)
    integral_cover = set()
    for m, weight in weights.items():
        require(complete(m), "incomplete Real-5 orbit POVM")
        for i, word in enumerate(words):
            if all(any(sum(x*y for x, y in zip(v, a)) == 0 for a in word) for v, _ in m):
                covers[i] += weight
                if m in bob:
                    integral_cover.add(i)
    upper = sum(weights.values())
    require(len(words) == 243 and min(covers) >= 1 and upper == Fraction(21, 2),
            "Real-5 fractional cover upper witness")
    require(len(bob) == 11 and len(integral_cover) == 243, "Real-5 integral upper witness")
    return {"state": "I/3", "settings": len(weights), "words_covered": len(words),
            "min_coverage": str(min(covers)), "upper_bound": str(upper), "integral_upper_bound": 11}


def check_routes():
    routes = read(HERE / "replays.json")
    covered, seen = set(), set()
    for route in routes:
        directory = relative_path(route["directory"])
        argv = route["argv"]
        entries = route["entries"]
        require(directory.is_dir() and argv and entries and set(entries) <= EXPECTED
                and len(entries) == len(set(entries)), "invalid replay route")
        if argv[0] == "bash":
            require(argv == ["bash", "verify_all.sh"], f"unexpected shell arguments: {argv}")
            files = argv[1:]
        else:
            require(argv[:2] == ["python3", "-B"] and len(argv) >= 3 and argv[2].endswith(".py"),
                    f"unexpected Python command: {argv}")
            files = argv[2:]
        for name in files:
            path = (directory / name).resolve()
            require(directory in path.parents and path.is_file(), f"missing replay input {path}")
        key = (directory, tuple(argv))
        require(key not in seen, f"duplicate replay route {key}")
        seen.add(key)
        covered.update(entries)
    require(covered == EXPECTED, f"missing replay routes: {sorted(EXPECTED - covered)}")
    return routes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay-entry", choices=sorted(EXPECTED), metavar="THM-…",
                      help="also run all proof commands associated with one audited entry")
    mode.add_argument("--replay-sources", action="store_true", help="also run every distinct proof command")
    args = parser.parse_args()
    records = check_records()
    refs, distinct = check_pins()
    routes = check_routes()
    print(json.dumps({"audit_entries": len(records), "status_counts": dict(Counter(
        r["status"] for r in records.values())), "pinned_file_references": refs,
        "distinct_pinned_files": distinct, "audited_metadata_sha256": AUDITED_ROWS_SHA256,
        "theorem_scope_tamper_rejected": True, "proof_commands": len(routes),
        "G05_full_cover_witness": real5_fractional_upper()}, indent=2), flush=True)
    failures = []
    for route in routes:
        if args.replay_sources or args.replay_entry in route["entries"]:
            argv = list(route["argv"])
            if argv[0] == "python3":
                argv[0] = sys.executable
            print(f"Replaying {' '.join(route['entries'])} in {route['directory']}", flush=True)
            child = subprocess.run(argv, cwd=relative_path(route["directory"]),
                                   env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            if child.returncode:
                failures.append((route["directory"], child.returncode))
    require(not failures, f"proof command failures: {failures}")


if __name__ == "__main__":
    main()
