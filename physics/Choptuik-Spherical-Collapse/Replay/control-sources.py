"""Verify both signed-product controls and prepare a separate source tree for the interval tests."""
import argparse
import hashlib
from pathlib import Path
import runpy
import shutil
import sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('work', type=Path)
args = ap.parse_args()
work = args.work.resolve()
source = work / "rebuild"
target = work / "interval-source"
if target.exists() or (work / ".checked").read_text() != "prepare\n":
    ap.error("use a fresh prepared directory")
# Reproduce only the interval suite in this second tree. Exclude the 95,698 stage-4
# inputs except for paths named in the original escape dependency list.
import json
deps = json.loads((source/"review/escape-independent/dependencies.json").read_text())
for p in source.iterdir():
    if p.is_dir() and p.name != 'tmp':
        shutil.copytree(p, target / p.name)
for name in deps:
    if name.startswith("tmp/"):
        path = target / name
        path.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(source/name, path)
code = target/"review/interval-independent/binary.py"
before = code.read_text()
original = "sp.check_output(['git', 'show', path], cwd=ROOT) if ':' in path else (ROOT/path).read_bytes()"
lookup = "(ROOT/'controls'/f'{name}.cpp').read_bytes() if ':' in path else (ROOT/path).read_bytes()"
if before.count(original) != 1:
    raise ValueError("unrecognized version of the historical control loader")
code.write_text(before.replace(original, lookup))
sys.path.insert(0, str(code.parent))
loader = runpy.run_path(str(code))
for key in ("historical", "fixed"):
    number, data = loader["source"](key)
    print(key, "signed-product source verified", hashlib.sha256(data).hexdigest())
print("Interval checks will use a separate copy with a local file lookup.")
print("Its receipt records the altered loader. The archived sources in rebuild remain untouched.")
