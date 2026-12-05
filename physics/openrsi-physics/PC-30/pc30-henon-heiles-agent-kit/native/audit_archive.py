"""Check the published frontier certificate against its recorded per-task outcomes."""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path

CERT_SHA256 = "9d73a292d043daf7f99ff2b6dcb481236b0d674b0bc66a244d469b04bcc7001f"
TASKS_SHA256 = "6d758d1fe0d4a3dbcc412cd0aca622366b947bbc3ea6c9aa342ac93f3b5993d5"
SIDES = ("L", "R", "B", "T", "C")


def read_pinned(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Archive hash mismatch for {path}")
    return json.loads(raw)


def check_receipt(cert, records):
    names = [h["name"] for h in cert["hsets"]]
    indices = {name: k for k, name in enumerate(names)}
    expected = defaultdict(set)
    graph = defaultdict(list)
    for src, dst in cert["coverings"]:
        i, j = indices[src], indices[dst]
        graph[src].append(dst)
        for side in SIDES:
            expected[f"{i}:{side}"].add(str(j))
        expected[f"{j}:None"].add(str(i))
    if set(records) != set(expected):
        raise ValueError("Task keys differ from the required forward and inverse tasks")
    segments = 0
    for key, targets in expected.items():
        outcomes, count, _ = records[key]
        if set(outcomes) != targets:
            raise ValueError(f"Recorded targets disagree for {key}")
        if any(verdict[0] is not True for verdict in outcomes.values()):
            raise ValueError(f"Failed verdict in {key}")
        if type(count) is not int or count <= 0:
            raise ValueError(f"Invalid segment count in {key}")
        segments += count
    for src, dst in cert["coverings"]:
        i, j = indices[src], str(indices[dst])
        left = records[f"{i}:L"][0][j][1]
        right = records[f"{i}:R"][0][j][1]
        if sorted((left, right)) != [-1, 1]:
            raise ValueError(f"Exit signs disagree with an oriented covering from {src} to {dst}")
    branch, = [v for v in names if len(graph[v]) == 2]
    lengths = []
    covered = set()
    for v in graph[branch]:
        visited = {branch}
        while v != branch:
            if v in visited or len(graph[v]) != 1:
                raise ValueError(f"Unexpected return graph at {v}")
            visited.add(v)
            v = graph[v][0]
        lengths.append(len(visited))
        covered.update(visited)
    if covered != set(names):
        raise ValueError("The two return paths do not visit all h-sets")
    return {"scope": "Archived task records and graph only. Flow integrations were not rerun.",
            "energy": str(Fraction(cert["E"])), "hsets": len(names),
            "coverings": len(cert["coverings"]), "recorded_tasks": len(records),
            "recorded_verdicts": sum(len(row[0]) for row in records.values()),
            "recorded_segment_integrations": segments, "branch": branch,
            "first_return_lengths": sorted(lengths),
            "certificate_sha256": CERT_SHA256, "task_record_sha256": TASKS_SHA256}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", required=True, type=Path)
    parser.add_argument("--tasks", required=True, type=Path)
    args = parser.parse_args()
    try:
        cert = read_pinned(args.certificate, CERT_SHA256)
        records = read_pinned(args.tasks, TASKS_SHA256)["tasks"]
        print(json.dumps(check_receipt(cert, records), indent=2))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
