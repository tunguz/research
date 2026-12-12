"""Restore two large proof files and verify them against their original manifests."""

import hashlib
import os
from pathlib import Path
from tempfile import NamedTemporaryFile


ROOT = Path(__file__).resolve().parent
PROOFS = (
    ("round5", "ks_uncond_R16.json.gz", 3),
    ("round6", "ks_uncond_R17_D2.lrat.gz", 5),
)


def digest(paths, output=None):
    sha = hashlib.sha256()
    for path in paths:
        with path.open("rb") as source:
            for chunk in iter(lambda: source.read(1024 * 1024), b""):
                sha.update(chunk)
                if output is not None:
                    output.write(chunk)
    return sha.hexdigest()


def restore(round_name, filename, part_count):
    directory = ROOT / "pc1816-unrestricted-5x8" / round_name / "proj13"
    checksums = (directory / "SHA256SUMS").read_text().splitlines()
    relative = "proofs/" + filename
    expected, = [s for s, f in (line.split(maxsplit=1) for line in checksums)
                 if f == relative]
    target = directory / relative
    if target.exists():
        if digest([target]) != expected:
            raise ValueError(f"Existing file failed verification, left untouched: {target}")
        print("Verified", filename)
        return
    parts = [ROOT / "proof-parts" / f"{filename}.part{i:02d}"
             for i in range(1, part_count + 1)]
    with NamedTemporaryFile(dir=target.parent, delete=False) as temporary:
        name = Path(temporary.name)
        try:
            if digest(parts, temporary) != expected:
                raise ValueError(f"Reassembled proof failed verification: {filename}")
            temporary.close()
            # Publish only the verified bytes, without replacing an existing file.
            os.link(name, target)
        finally:
            name.unlink()
    print("Restored and verified", filename)


if __name__ == "__main__":
    for entry in PROOFS:
        restore(*entry)
