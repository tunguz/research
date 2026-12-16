"""Build the local PC-3461 horizon review packet from an explicit file list."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "output/PC-3461-review.zip"
PAPER = "output/pdf/PC-3461-biaxial-horizons"
RESPONSE = "review/response-2026-12-14"
FILES = {
    "": """
        AXIS_PARITY.md BIFURCATION.md COMPACTNESS.md CONNECTIVITY.md
        FINITE_PROGRESS.md FIXED_AXIS.md GEOMETRY.md NODAL_DOMAINS.md
        POSITIVE.md POSITIVE_ISOMETRIES.md SHOT_EXAMPLES.md SOLUTION.md
        UNIFORM_SHOT.md angular_orders.py nodal_shoot.py odd_peak_centres.txt
        shot_examples.py verify_odd_peaks.py
    """,
    "research": """
        README.md census.cpp census.html census.md census.py census_brackets.py
        census_levels.csv census_lines.csv.gz census_reverse.csv census_roots.csv.gz
        census_view.py charge_audit.py checks.txt durkee_reall.py literature.md
        physics.csv physics.md physics.py physics_series.py physics_transverse.py
        package_review.py
    """,
    "research/detached": "README.md rays.cpp replay.txt search.py",
    "review/independent-2026-12-14": "branch_check.py",
    RESPONSE: """
        README.md area_numerical.py area_sign.py block_check.py exact.txt
        notes.patch numerical.txt sample_brackets.csv sample_brackets.py
    """,
}
GUIDE = """# PC-3461 · Near-horizon research draft · 15 December 2026

Read the [15-page manuscript](output/pdf/PC-3461-biaxial-horizons.pdf) or
[its source](output/pdf/PC-3461-biaxial-horizons.tex). The classification
for negative cosmological constant is implicit. Section 8 compares areas
at the same two spins near the first seed. The difference has both signs.

* [Calculation guide and replay commands](research/README.md#reproduce)
* [Tilted area calculation and review record](review/response-2026-12-14/README.md)
* [Census](research/census.md) and [separate search for detached families](research/detached/README.md)
* [Prior work](research/literature.md) and [physics note](research/physics.md)

This is a selection from the full project. Some links in the notes point
to that larger checkout. The Lean builds, original controlled-access
materials, historical PDF versions and separate Kerr exterior study are
outside this packet. No outside review or priority is claimed.

Run `shasum -a 256 -c SHA256SUMS` from this directory to check the files.
"""


def packet():
    names = [(Path(folder) / name).as_posix()
             for folder, group in FILES.items() for name in group.split()]
    names += [PAPER + ext for ext in (".pdf", ".tex")]
    data = {name: (ROOT / name).read_bytes() for name in names}
    data["README.md"] = GUIDE.encode()
    data["SHA256SUMS"] = "".join(
        f"{sha256(data[name]).hexdigest()}  {name}\n" for name in sorted(data)
    ).encode()
    return {"PC-3461/" + k: v for k, v in sorted(data.items())}


def main():
    data = packet()
    with TemporaryDirectory(dir=ARCHIVE.parent) as directory:
        path = Path(directory) / ARCHIVE.name
        with ZipFile(path, "w") as out:
            for name, contents in data.items():
                info = ZipInfo(name, (2026, 12, 15, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                out.writestr(info, contents, compress_type=ZIP_DEFLATED, compresslevel=9)
        with ZipFile(path) as check:
            if check.namelist() != list(data) or any(
                    check.read(name) != value for name, value in data.items()):
                raise ValueError("archive round trip failed")
        path.replace(ARCHIVE)
    print(len(data), "members verified")
    print(sha256(ARCHIVE.read_bytes()).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
