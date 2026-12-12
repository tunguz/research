#!/usr/bin/env python3
"""Independent re-check of followup/SHA256SUMS with hashlib (no shasum).

Also lists files in followup/ that SHA256SUMS does not cover, and checks
that every entry is a regular file (not a symlink) inside the project.

Usage: python -B hash_check.py OUT.json
"""
import hashlib
import json
import os
import sys
from pathlib import Path

FOLLOWUP = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/"
                "pc1816-unrestricted-5x8/followup")


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def main(out):
    lines = (FOLLOWUP / "SHA256SUMS").read_text().splitlines()
    rows = []
    for line in lines:
        if not line.strip():
            continue
        digest, name = line.split(None, 1)
        name = name.strip()
        if name.startswith("*"):          # binary-mode marker of sha256sum
            name = name[1:]
        p = (FOLLOWUP / name)
        info = {"name": name, "expected": digest.lower()}
        info["exists"] = p.exists()
        info["is_symlink"] = p.is_symlink()
        if p.exists():
            info["resolved"] = str(p.resolve())
            info["size"] = p.stat().st_size
            info["actual"] = sha256_of(p)
            info["match"] = info["actual"] == info["expected"]
        else:
            info["match"] = False
        rows.append(info)
    covered = {(FOLLOWUP / r["name"]).resolve() for r in rows}
    uncovered = sorted(str(p.name) for p in FOLLOWUP.iterdir()
                       if p.is_file() and p.resolve() not in covered
                       and p.name != "SHA256SUMS")
    report = {"entries": len(rows), "all_match": all(r["match"] for r in rows),
              "any_symlink": any(r["is_symlink"] for r in rows),
              "followup_files_not_covered (excluding SHA256SUMS itself)": uncovered,
              "rows": rows}
    Path(out).write_text(json.dumps(report, indent=2) + "\n")
    for r in rows:
        print(("OK  " if r["match"] else "BAD ") + r["name"])
    print("entries", len(rows), "all_match", report["all_match"],
          "uncovered", uncovered)


if __name__ == "__main__":
    main(sys.argv[1])
