#!/usr/bin/env python3
"""Install the pinned Boost headers into a local directory for the portable search build."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import tempfile
from urllib.request import urlopen
import zipfile

URL = "https://conda.anaconda.org/conda-forge/osx-arm64/libboost-headers-1.88.0-hce30654_9.conda"
SHA256 = "e565befe861a3aae4358beb05e45eafc6111cb847b7394b84b3cb5c9069ac243"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path, help="new directory for the Boost include tree")
    ap.add_argument("--archive", type=Path, help="use an already-downloaded conda package")
    a = ap.parse_args()
    if a.directory.exists():
        ap.error("choose a new directory")
    try:
        import zstandard
    except ImportError:
        ap.error("install zstandard into this Python environment first")
    a.directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=a.directory.parent) as tmp:
        tmp = Path(tmp)
        archive = a.archive
        if archive is None:
            archive = tmp / "boost.conda"
            with urlopen(URL, timeout=45) as resp, archive.open("wb") as f:
                shutil.copyfileobj(resp, f)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != SHA256:
            ap.error("Boost download digest differs from the pinned source")
        extract = tmp / "headers"
        with zipfile.ZipFile(archive) as zip_file:
            pkg, = [n for n in zip_file.namelist() if n.startswith("pkg-") and n.endswith(".tar.zst")]
            with zip_file.open(pkg) as compressed, zstandard.ZstdDecompressor().stream_reader(compressed) as stream:
                with tarfile.open(fileobj=stream, mode="r|") as tf:
                    for entry in tf:
                        name = PurePosixPath(entry.name)
                        if entry.isfile() and name.parts[:2] == ("include", "boost") and ".." not in name.parts:
                            dest = extract.joinpath(*name.parts)
                            dest.parent.mkdir(parents=True, exist_ok=True)
                            with dest.open("xb") as f:
                                shutil.copyfileobj(tf.extractfile(entry), f)
        extract.rename(a.directory)
    print(a.directory / "include")


if __name__ == "__main__":
    main()
