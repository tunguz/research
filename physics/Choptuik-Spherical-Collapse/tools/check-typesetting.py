"""Build the source ZIP in isolation. Compare the full article and all six excerpts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import re
import subprocess
import zipfile
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "Submission/choptuik-spherical-threshold.pdf"
STARTS = [92, 119, 144, 153, 187, 207, 236]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def pixels(pdf, low=0, high=236):
    cmd = ["pdftoppm", "-r", "72", "-f", str(low + 1), "-l", str(high), str(pdf)]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE) as proc:
        result = hashlib.file_digest(proc.stdout, "sha256").hexdigest()
        require(proc.wait() == 0, "PDF rendering")
    return result


def contents(reader, low, high, excerpt=False):
    def flatten(items):
        for item in items:
            if isinstance(item, list):
                yield from flatten(item)
            else:
                yield item
    locations = {name: reader.get_destination_page_number(d)
                 for name, d in reader.named_destinations.items()}
    require(all(0 <= n < len(reader.pages) for n in locations.values()), "invalid named destination")
    outline = []
    for item in flatten(reader.outline):
        n = reader.get_destination_page_number(item)
        require(0 <= n < len(reader.pages), "invalid bookmark")
        if low <= n < high:
            outline.append((item.title, n-low))
    links = []
    for i in range(low, high):
        for ref in reader.pages[i].get("/Annots", []):
            obj = ref.get_object()
            if obj["/Subtype"] != "/Link":
                continue
            a = obj["/A"]
            if a["/S"] == "/URI":
                uri = a["/URI"]
                require(uri.startswith(("https://", "http://", "mailto:")), uri)
                links.append((i-low, "URI", uri))
            else:
                name = a["/D"]
                n = locations[name]
                if low <= n < high:
                    links.append((i-low, name, n-low))
                else:
                    require(not excerpt, "broken link in excerpt")
    return outline, links


def inspect(path):
    reader = PdfReader(path)
    require(len(reader.pages) == 236, "volume length")
    fields = ["/Title", "/Subject", "/Author", "/Affiliation", "/Email", "/Keywords"]
    meta = [reader.metadata[name] for name in fields]
    require(meta[2:5] == ["Bojan Tunguz", "TabulAI", "bojan@tabul.ai"], "metadata")
    positions = [reader.get_destination_page_number(reader.named_destinations[f"supp.{i}"])
                 for i in range(1, 7)]
    require(positions == STARTS[:-1], "supplement page numbers")
    raw = subprocess.check_output(["pdftotext", "-layout", str(path), "-"])
    require(b"??" not in raw, "unresolved reference")
    bookmarks, links = contents(reader, 0, len(reader.pages))
    hashed = pixels(path)
    print(path.name, len(bookmarks), "bookmarks,", len(links), "links, raster SHA-256", hashed)
    return meta, bookmarks, links, raw, hashed


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--offline", action="store_true", help="use the existing Tectonic cache")
    cli.add_argument("--redrawn", type=Path, help="optional full PDF compiled with regenerated figures")
    args = cli.parse_args()
    reference = inspect(PAPER)
    with TemporaryDirectory(prefix="choptuik-tex-") as scratch:
        work = Path(scratch)
        with zipfile.ZipFile(ROOT / "Submission/choptuik-latex.zip") as z:
            files = {str(p.relative_to(ROOT / "LaTeX")): p for p in (ROOT / "LaTeX").rglob("*")
                     if p.is_file() and p.suffix in (".tex", ".pdf") and p.name != "paper.pdf"}
            require(len(z.infolist()) == len(files) == 41 and set(z.namelist()) == files.keys(), "source list")
            for name, src in files.items():
                data = z.read(name)
                require(data == src.read_bytes(), name)
                (work / name).parent.mkdir(parents=True, exist_ok=True)
                (work / name).write_bytes(data)
        cmd = ["tectonic", "--keep-logs"]
        if args.offline:
            cmd.append("--only-cached")
        subprocess.run(cmd + ["paper.tex"], cwd=work, check=True)
        log = (work / "paper.log").read_text(errors="replace")
        require(not re.search("undefined (?:references|citations)|Overfull|LaTeX Warning|multiply defined|^!",
                              log, re.I | re.M), "review the TeX log")
        require(inspect(work / "paper.pdf") == reference, "ZIP build differs from submission PDF")
    if args.redrawn:
        require(inspect(args.redrawn) == reference, "redrawn PDF differs from submission PDF")
    volume = PdfReader(PAPER)
    parts = sorted((ROOT / "Supplements").glob("S*.pdf"))
    require(len(parts) == 6, "number of reading copies")
    for path, low, high in zip(parts, STARTS[:-1], STARTS[1:]):
        rd = PdfReader(path)
        require(len(rd.pages) == high-low, path.name)
        require(rd.page_labels == [str(i+1) for i in range(low, high)], path.name)
        require(rd.metadata.author == volume.metadata.author, path.name)
        require(contents(rd, 0, high-low, True) == contents(volume, low, high), path.name)
        require(pixels(path, 0, high-low) == pixels(PAPER, low, high), path.name)
        print(path.name, "matches the corresponding pages, bookmarks and in-range links.")
    print("Typesetting and reading-copy checks passed.")


if __name__ == "__main__":
    main()
