"""Write standard Lean --setup metadata for the restored public CFSG cache.

The source header determines all imports. Supplying only the public .olean
part of a module matches what Lake does for a normal (non-'all') import.
Other dependencies are resolved from LEAN_PATH as usual.
"""
import argparse
import json
import os
from pathlib import Path

CACHE = Path(__file__).resolve().parents[1] / ".lake/verification/lib/lean"


def public_artifacts(directory):
    directory = directory.resolve(strict=True)
    for folder, _, files in os.walk(directory):
        base = Path(folder)
        prefix = base.relative_to(directory).parts
        available = set(files)
        for filename in sorted(files):
            if not filename.endswith(".olean"):
                continue
            stem = filename[:-len(".olean")]
            name = ".".join((*prefix, stem))
            ir = [str(base / (stem + suffix)) for suffix in (".ir.sig", ".ir")
                  if stem + suffix in available]
            yield name, [[str(base / filename)], ir]


def write_setup(name, output, overlay=None):
    artifacts = dict(public_artifacts(CACHE))
    if overlay is not None:
        artifacts.update(public_artifacts(overlay))
    setup = {"name": name, "isModule": True, "importArts": artifacts,
             "dynlibs": [], "plugins": [], "options": {}}
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        json.dump(setup, stream, separators=(",", ":"))
    print(f"Wrote {len(artifacts)} public artifact paths to {output}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="name of the source module, e.g. CFSG.Statement")
    parser.add_argument("output", type=Path, help="output path for --setup=FILE")
    parser.add_argument("--overlay", type=Path, help="prefer rebuilt modules under this directory")
    args = parser.parse_args()
    write_setup(args.name, args.output, args.overlay)
