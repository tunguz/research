#!/usr/bin/env python3
"""Create a disposable replay tree from the published materials. Python 3.11+."""
import argparse
import hashlib
import lzma
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
import tarfile
import zipfile

HERE = Path(__file__).resolve().parent
TABLES = Path("output/verification/inputs/rt")
ART = Path("paper/four_stage_external")
REFERENCE = {
    "RefA.dat": "5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b",
    "RefAplusB.dat.xz": "96ab2eec8410d1bf22d6f8256952c0c903b5f3b55080594c24ec0508f036fd11",
}
FINE = "db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9"
SMALL = "choptuik-compact-inputs.zip"
LARGE = "choptuik-proposals.zip"
INPUTS = {
    SMALL: ("426e8be9021b31e0cdddfd68f5b7d2b1dad75039bedb521b56165e8f6bc7468a", 695),
    LARGE: ("de1b796d08a95dc3e7ac226bc6b8274e6b790f06b221dff0eee608eb19881dc9", 95003),
}
LOGICAL = "71621ad5f61ddcf171daa90db809ff39c53d819001615c4bd0d25a7bea048960"


def need(test, label):
    if not test:
        raise ValueError(label)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def copy_sources(work):
    index = HERE / "FILES.sha256"
    lines = index.read_text(encoding="utf-8").splitlines()
    for line in lines:
        digest, name = line.split("  ", 1)
        route = PurePosixPath(name)
        need(not route.is_absolute() and ".." not in route.parts and
             str(route) == name and "\\" not in name, name)
        src = HERE / name
        need(src.resolve().is_relative_to(HERE) and not src.is_symlink(), name)
        need(sha(src) == digest, name)
        target = work / name
        target.parent.mkdir(exist_ok=True, parents=True)
        with src.open("rb") as source, target.open("xb") as dest:
            shutil.copyfileobj(source, dest)
    print("Checked and copied", len(lines), "distribution files", flush=True)


def tables(source, work):
    if source.is_dir():
        for name, expected in REFERENCE.items():
            f = source / name
            need(sha(f) == expected, f"unexpected reference table {name}")
            shutil.copyfile(f, work / TABLES / name)
    else:
        with tarfile.open(source, "r:*") as archive:
            for member, name in (("anc/sourcecode/RefA.dat", "RefA.dat"),
                                 ("anc/RefAplusB.dat", "RefAplusB.dat.xz")):
                info = archive.getmember(member)
                need(info.isfile() and info.size <= 129115501, member)
                with archive.extractfile(info) as src:
                    data = src.read()
                fine = name.endswith(".xz")
                need(hashlib.sha256(data).hexdigest() == (FINE if fine else REFERENCE[name]), member)
                if fine:
                    print("Compressing the refined table with XZ", flush=True)
                    data = lzma.compress(data, format=lzma.FORMAT_XZ, preset=3)
                need(hashlib.sha256(data).hexdigest() == REFERENCE[name],
                     "XZ representation differs from the audited file. See the reference notes.")
                (work / TABLES / name).write_bytes(data)
    need(hashlib.sha256(lzma.decompress((work / TABLES / "RefAplusB.dat.xz").read_bytes())).hexdigest()
         == FINE, "raw refined table")
    print("Verified the two Reiterer–Trubowitz inputs", flush=True)


def unpack(folder, work, full):
    inventory = work / "controls/proposal-payloads.sha256"
    need(sha(inventory) == LOGICAL, "input inventory checksum")
    paths = {s.split("  ", 1)[1] for s in inventory.read_text().splitlines()}
    need(len(paths) == 95698, "input inventory length")
    groups = {}
    for key in ([SMALL, LARGE] if full else [SMALL]):
        expected, count = INPUTS[key]
        source = folder / key
        need(sha(source) == expected, key)
        with zipfile.ZipFile(source) as z:
            names = set(z.namelist())
            need(len(z.infolist()) == len(names) == count and names <= paths, key)
            for item in z.infolist():
                path = PurePosixPath(item.filename)
                need(item.filename.startswith("tmp/") and "\\" not in item.filename and
                     ".." not in path.parts and str(path) == item.filename and
                     not stat.S_ISLNK(item.external_attr >> 16) and not item.is_dir(), item.filename)
            groups[key] = names
    if full:
        need(groups[SMALL].isdisjoint(groups[LARGE]) and
             (groups[SMALL] | groups[LARGE]) == paths, "raw inputs overlap or are incomplete")
    for key in groups:
        with zipfile.ZipFile(folder / key) as z:
            for item in z.infolist():
                dest = work / item.filename
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as out, z.open(item) as src:
                    shutil.copyfileobj(src, out)
        print("Expanded", len(groups[key]), "input files from", key, flush=True)


def run(work, *args):
    print("+", *args, flush=True)
    subprocess.run([sys.executable, *args], cwd=work, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["article", "quick", "prepare"])
    ap.add_argument("directory", type=Path, help="new work directory outside the source tree")
    ap.add_argument("--rt", required=True, type=Path, help="arXiv 1203.3766v1 source tarball or table directory")
    ap.add_argument("--inputs", type=Path, help="directory containing the Zenodo data ZIPs")
    opts = ap.parse_args()
    root = opts.directory.resolve()
    if root.exists() or root.is_relative_to(HERE):
        ap.error("use a nonexistent directory outside this source tree")
    if opts.mode != "article" and not opts.inputs:
        ap.error("--inputs is required for quick and prepare")
    work = root / "rebuild"
    work.mkdir(parents=True)
    copy_sources(work)
    tables(opts.rt, work)
    if opts.mode != "article":
        unpack(opts.inputs, work, opts.mode == "prepare")
    if opts.mode == "prepare":
        run(work, "-E", "-B", "-S", "paper/four_stage_review/bundle.py", "--verify-inputs")
    before = {p.name: sha(p) for p in (work / ART / "supplements").glob("*.tex")}
    run(work, "-I", "-B", "-S", str(ART / "assemble.py"))
    need(len(before) == 6 and before == {p.name: sha(p) for p in (work / ART / "supplements").glob("*.tex")},
         "supplement reassembly")
    run(work, "-E", "-B", "-S", str(ART / "check_claims.py"))
    run(work, "-I", "-B", "-S", "review/neon-2026-12-18/check_margins.py", "--self-test")
    run(work, "-E", "-B", "-S", "check-archive.py")
    run(work, "-E", "-B", "-S", "review/whole-reconstruction-audit/test_joins.py", "-v")
    if opts.mode != "article":
        run(work, "-E", "-B", "-S", "review/chain-audit/replay.py")
    (root / ".checked").write_text(opts.mode + "\n")
    print("Completed", opts.mode, "in", root)
    print("This checks stored evidence and interfaces. Fresh numerical reconstruction is separate.")


if __name__ == "__main__":
    main()
