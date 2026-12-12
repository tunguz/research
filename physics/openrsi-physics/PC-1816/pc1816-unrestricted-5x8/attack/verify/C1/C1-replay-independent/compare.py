#!/usr/bin/env python3
"""Compare fresh replay outputs with followup/exact-results.json.

Three levels per run:
  strict  - recursive equality with type checks (bool/int/float/None/str
            distinct), identical dict key sets AND key order, list order;
  text    - stdout (minus trailing newline) byte-equal to
            json.dumps(receipt_part, indent=2);
  python  - receipt "python" field equals the interpreter version of the run.
Also compares the C1 track's archived Astra-rerun logs with the receipt.

Usage: python -B compare.py OUT.json
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8")
RECEIPT_PATH = ROOT / "followup" / "exact-results.json"
TRACK_LOGS = ROOT / "attack" / "povm" / "verify" / "logs"


def strict_diff(a, b, path="$"):
    """Return a list of differences (empty list = identical)."""
    if type(a) is not type(b):
        return [f"{path}: type {type(a).__name__} != {type(b).__name__}"]
    if isinstance(a, dict):
        out = []
        if list(a) != list(b):
            out.append(f"{path}: keys/order {list(a)} != {list(b)}")
        for k in a:
            if k in b:
                out += strict_diff(a[k], b[k], f"{path}.{k}")
        return out
    if isinstance(a, list):
        if len(a) != len(b):
            return [f"{path}: length {len(a)} != {len(b)}"]
        out = []
        for i, (x, y) in enumerate(zip(a, b)):
            out += strict_diff(x, y, f"{path}[{i}]")
        return out
    return [] if a == b else [f"{path}: {a!r} != {b!r}"]


def receipt_part(receipt, tag):
    if tag.endswith("eisenstein"):
        return receipt["maximally_entangled_22_basis_library"]
    if tag.endswith("witness"):
        return receipt["real_analogue_upper_bound"]
    if tag.endswith("lowerbound"):
        return receipt["real_analogue_lower_bound"]
    for name, settings, distinct in (("metric_4_distinct", 4, True),
                                     ("metric_4_coincident", 4, False),
                                     ("metric_5_distinct", 5, True),
                                     ("metric_5_coincident", 5, False)):
        if tag.endswith(name):
            hits = [r for r in receipt["metric_graph_obstructions"]
                    if r["settings"] == settings and r["assume_all_rays_distinct"] is distinct]
            assert len(hits) == 1
            return hits[0]
    raise KeyError(tag)


def main(out):
    raw = RECEIPT_PATH.read_text()
    receipt = json.loads(raw)
    index = json.loads((HERE / "logs" / "replay_index.json").read_text())
    rows = {}
    for tag, rec in sorted(index.get("runs", {}).items()):
        if "_trace_" in tag:
            continue
        text = (HERE / "logs" / "replay" / f"{tag}.out").read_text()
        err = (HERE / "logs" / "replay" / f"{tag}.err").read_text()
        part = receipt_part(receipt, tag)
        try:
            got = json.loads(text)
            diffs = strict_diff(got, part)
        except json.JSONDecodeError as exc:
            got, diffs = None, [f"stdout is not JSON: {exc}"]
        interp = rec["cmd"][0]
        version = index["interpreters"][interp].split()[0]
        rows[tag] = {"returncode": rec["returncode"], "stderr_empty": err == "",
                     "strict_equal": not diffs, "diffs": diffs[:20],
                     "text_equal": text.rstrip("\n") == json.dumps(part, indent=2),
                     "interpreter_version": version,
                     "receipt_python_field_matches": receipt["python"] == version}
    # Coverage: which receipt parts were reproduced by a clean py3.9.6 run?
    covered = {}
    for key in ("maximally_entangled_22_basis_library", "real_analogue_upper_bound",
                "real_analogue_lower_bound"):
        covered[key] = any(r["strict_equal"] and r["text_equal"] and r["returncode"] == 0
                           and r["interpreter_version"] == "3.9.6"
                           and receipt_part(receipt, t) is receipt[key]
                           for t, r in rows.items())
    for i, part in enumerate(receipt["metric_graph_obstructions"]):
        covered[f"metric_graph_obstructions[{i}]"] = any(
            r["strict_equal"] and r["returncode"] == 0 and r["interpreter_version"] == "3.9.6"
            and receipt_part(receipt, t) is part for t, r in rows.items())
    # The C1 track's own archived reruns of Astra's scripts.
    track = {}
    for name, key in (("astra_eisenstein.json", "maximally_entangled_22_basis_library"),
                      ("astra_witness.json", "real_analogue_upper_bound"),
                      ("astra_lowerbound.json", "real_analogue_lower_bound")):
        p = TRACK_LOGS / name
        if p.exists():
            try:
                track[name] = {"strict_equal": not strict_diff(json.loads(p.read_text()), receipt[key])}
            except json.JSONDecodeError as exc:
                track[name] = {"error": str(exc)}
        else:
            track[name] = {"missing": True}
    report = {"receipt_top_level_keys": list(receipt),
              "receipt_python_field": receipt["python"],
              "runs": rows, "receipt_parts_reproduced_by_clean_py396_run": covered,
              "track_logs_vs_receipt": track}
    Path(out).write_text(json.dumps(report, indent=2) + "\n")
    for tag, r in rows.items():
        print(f"{tag:34s} rc={r['returncode']} strict={r['strict_equal']} "
              f"text={r['text_equal']} py={r['interpreter_version']} "
              f"stderr_empty={r['stderr_empty']} {r['diffs'][:2]}")
    print("covered:", covered)
    print("track logs:", track)


if __name__ == "__main__":
    main(sys.argv[1])
