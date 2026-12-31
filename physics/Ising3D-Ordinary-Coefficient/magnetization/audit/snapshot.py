"""Identify the TeX and Lean inputs and verify the dependency checkouts."""
import hashlib
import json
from pathlib import Path
import subprocess

project = Path(__file__).resolve().parents[1]
paper = project.parent / "LaTeX/main.tex"


def digest(files):
    lines = (hashlib.sha256(p.read_bytes()).hexdigest() + "  " +
             p.relative_to(project).as_posix() + "\n" for p in files)
    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


print("Manuscript SHA-256", hashlib.sha256(paper.read_bytes()).hexdigest())
source = [project / name for name in ("lakefile.toml", "lean-toolchain",
          "lake-manifest.json", "Audit.lean", "Magnetization.lean")]
source.extend(sorted((project / "Magnetization").rglob("*.lean")))
print("Project snapshot SHA-256", digest(source))
print("Supplement snapshot SHA-256", digest(sorted((project / "audit").glob("*.lean"))))
for package in json.loads((project / "lake-manifest.json").read_text())["packages"]:
    root = project / ".lake/packages" / package["name"]

    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

    commit = git("rev-parse", "HEAD")
    if commit != package["rev"] or git("status", "--porcelain"):
        raise SystemExit(f"Dependency differs from manifest or is modified: {package['name']}")
    print(package["name"], commit)
