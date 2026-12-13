#!/usr/bin/env python3
"""Reconstruct a pinned case-sensitive CFSG source checkout and check every Git blob.

No Git working tree or prebuilt objects are copied. The sparse checkout supplies
the pinned commit's tree, including object IDs for paths absent on this platform.
On macOS the disk image holds source files only. Build files live outside it.
"""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import subprocess as sp
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".lake/source"
VOLUME = BASE / "volume"
SOURCE = VOLUME / "CFSG"
IMAGE = BASE / "DoroSource.sparsebundle"
GIT = ROOT / ".lake/packages/cfsg"
PIN = "b74053fde8c09f763d5537cedc5270ef8a8676b0"
TREE = "75e04c8a17b37db252888804008907cc90e425b3"
URL = f"https://codeload.github.com/AxiomMath/CFSG/tar.gz/{PIN}"
ARCHIVE = BASE / "source.tar.gz"


def prepare():
    VOLUME.mkdir(exist_ok=True, parents=True)
    if platform.system() == "Darwin" and not os.path.ismount(VOLUME):
        if any(VOLUME.iterdir()):
            raise SystemExit("Nonempty source mountpoint")
        if not IMAGE.exists():
            sp.run(["hdiutil", "create", "-type", "SPARSEBUNDLE", "-fs", "Case-sensitive APFS",
                    "-size", "512g", "-volname", "DoroSource", IMAGE], check=True)
        sp.run(["hdiutil", "attach", "-noautoopen", "-nobrowse", "-mountpoint", VOLUME,
                IMAGE], check=True)
    with tempfile.TemporaryDirectory(dir=VOLUME) as tmp:
        Path(tmp, "W.bin").touch()
        if Path(tmp, "w.bin").exists():
            raise SystemExit("CFSG requires a case-sensitive source filesystem")
    SOURCE.mkdir(exist_ok=True)
    for d in ("build/packages", "logs"):
        (BASE / d).mkdir(parents=True, exist_ok=True)
    for link, dest in [(BASE / "CFSG", SOURCE), (SOURCE / ".lake", BASE / "build")]:
        if not link.exists():
            link.symlink_to(dest, target_is_directory=True)
        if link.resolve() != dest.resolve():
            raise SystemExit(f"Unexpected target at {link}")


def git(*args):
    return sp.check_output(["git", "-C", GIT, *args])


def entries():
    if git("rev-parse", PIN + "^{tree}").decode().strip() != TREE:
        raise SystemExit("Wrong CFSG tree")
    files = {}
    for rec in git("ls-tree", "-rz", PIN).split(b"\0")[:-1]:
        attrs, path = rec.split(b"\t", 1)
        mode, kind, oid = attrs.split()
        if mode != b"100644" or kind != b"blob":
            raise SystemExit(f"Unexpected entry {path}")
        files[path.decode()] = oid.decode()
    return files


def blob(src, n, out=None):
    h = hashlib.sha1(f"blob {n}\0".encode())
    while n:
        data = src.read(min(n, 1 << 20))
        if not data:
            raise SystemExit("Truncated Git blob")
        h.update(data)
        if out:
            out.write(data)
        n -= len(data)
    return h.hexdigest()


def check(p, expected):
    if p.is_symlink() or not p.is_file():
        raise SystemExit(f"Expected regular file {p}")
    with p.open("rb") as f:
        if blob(f, p.stat().st_size) != expected:
            raise SystemExit(f"Unexpected content at {p}")


def populate(files, stream):
    prefix = f"CFSG-{PIN}/"
    seen = set()
    total = 0
    with tarfile.open(mode="r|gz", fileobj=stream, bufsize=1 << 18) as archive:
        for member in archive:
            if member.isdir():
                continue
            name = member.name.removeprefix(prefix)
            if not member.isfile() or name not in files or name in seen:
                raise SystemExit(f"Unexpected archive entry {member.name}")
            seen.add(name)
            dest = SOURCE / name
            if not dest.parent.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                check(dest, files[name])
            else:
                tmp = dest.with_name(dest.name + ".source-part")
                with archive.extractfile(member) as src, tmp.open("wb") as out:
                    if blob(src, member.size, out) != files[name]:
                        raise SystemExit(f"Git blob mismatch in {name}")
                tmp.replace(dest)
            total += member.size
            if len(seen) % 10000 == 0:
                print(f"Verified {len(seen)} files, {total} bytes through {name}", flush=True)
    if seen != files.keys():
        raise SystemExit(f"Missing {len(files.keys()-seen)} paths")
    print(f"Verified {len(seen)} Git blobs, {total} bytes", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verify", action="store_true", help="recheck existing sources without downloading")
    ap.add_argument("--bootstrap", action="store_true", help="only create volume and Lake configuration")
    args = ap.parse_args()
    prepare()
    files = entries()
    if args.bootstrap:
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            if not (SOURCE / name).exists():
                (SOURCE / name).write_bytes(git("show", f"{PIN}:{name}"))
            check(SOURCE / name, files[name])
        return
    if args.verify:
        for name, oid in files.items():
            check(SOURCE / name, oid)
        print(f"Verified all {len(files)} Git blobs")
    else:
        if not ARCHIVE.exists():
            tmp = ARCHIVE.with_suffix(".gz.tmp")
            sp.run(["curl", "-fsSL", "--retry", "3", "--connect-timeout", "30", "--speed-limit",
                    "4096", "--speed-time", "180", "-o", tmp, URL], check=True)
            tmp.replace(ARCHIVE)
        with ARCHIVE.open("rb") as f:
            populate(files, f)
    (BASE / "checkout.ok").write_text(f"{PIN} {TREE} {len(files)}\n")


if __name__ == "__main__":
    main()
