#!/usr/bin/env python3
"""Check out source files from pinned Git objects without importing build directories."""
from pathlib import Path
import json
import subprocess as sp
base = Path(__file__).resolve().parents[1]
root = base / ".lake/source/CFSG"

def git(pkg, *args):
    return sp.check_output(["git", "-C", pkg, *args], text=True).strip()

for spec in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    name, rev = spec["name"], spec["rev"]
    pkg = root / ".lake/packages" / name
    old = base / ".lake/packages" / name
    if not pkg.exists():
        pkg.parent.mkdir(parents=True, exist_ok=True)
        if (old / ".git").is_dir() and git(old, "rev-parse", "HEAD") == rev:
            sp.run(["git", "clone", "--quiet", "--no-hardlinks", "--no-checkout",
                    old, pkg], check=True)
            git(pkg, "remote", "set-url", "origin", spec["url"])
        else:
            sp.run(["git", "init", "-q", pkg], check=True)
            git(pkg, "remote", "add", "origin", spec["url"])
            git(pkg, "fetch", "--no-tags", "--depth=1", "origin", rev)
        git(pkg, "checkout", "-q", "--detach", rev)
    if git(pkg, "rev-parse", "HEAD") != rev or git(pkg, "diff", "--name-only", "HEAD"):
        raise SystemExit(f"{name}: changed sources or wrong revision")
    print(name, rev, flush=True)
