"""Get exactly the original CLMX comparator source pair and all Lake pins into an isolated directory."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

PROOF = "7d14b66c2bc91ebcd5ba5d7d6dc376e5452d0fc2"
STATEMENT = "617ae04d382f30973fb78be89505f12143cf7a9d"
URL = "https://github.com/TheoryLandscape/three-dimensional-ising-model-lean.git"


def checkout(folder, url, rev):
    folder.mkdir(parents=True, exist_ok=True)
    def git(*args):
        return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()
    if not (folder / ".git").is_dir():
        if any(folder.iterdir()):
            raise ValueError(f"Expected an empty directory at {folder}")
        git("init", "-q")
        git("remote", "add", "origin", url)
    if git("remote", "get-url", "origin") != url:
        raise ValueError(f"Wrong origin at {folder}")
    if not (folder / ".git/shallow").is_file():
        git("fetch", "-q", "--depth=1", "origin", rev)
        git("checkout", "-q", "--detach", rev)
    if git("rev-parse", "HEAD") != rev or git("status", "--porcelain", "-uno"):
        raise ValueError(f"Unexpected commit or tracked changes in {folder}")
    print(folder.name, rev, flush=True)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    checkout(root, URL, PROOF)
    pins = json.loads((root/"lake-manifest.json").read_text())["packages"]
    if {p["name"]: p["rev"] for p in pins}["three_dimensional_ising_model"] != STATEMENT:
        raise ValueError("Wrong challenge pin")
    def fetch(p):
        if not p["url"].startswith("https://github.com/") or not p["name"].isidentifier():
            raise ValueError("Expected GitHub dependencies with simple package names")
        checkout(root / ".lake" / "packages" / p["name"], p["url"], p["rev"])
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(fetch, pins))
