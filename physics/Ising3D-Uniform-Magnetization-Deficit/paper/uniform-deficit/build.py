"""Typeset the standalone article and bundle the audited Lean sources."""

import argparse
import hashlib
import io
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
RESEARCH = BASE / "research" / "jacobi_bounds"
SRC = RESEARCH / "clmx"
NAME = "ising-uniform-deficit"
INPUT = re.compile(r"^\\input\{([a-z]+)\}[ \t]*$", re.MULTILINE)
ISSUE = re.compile(r"^.*(?:Warning:|Overfull \\[hv]box|Underfull \\[hv]box|"
                   r"Missing character:|^!).*$", re.MULTILINE)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(f"{sha(data)}  {name}\n" for name, data in sorted(files.items())).encode()


def pack(files, prefix=""):
    buf = io.BytesIO()
    with ZipFile(buf, "w") as z:
        for name, data in sorted(files.items()):
            entry = ZipInfo(prefix + name, (2027, 1, 1, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(io.BytesIO(buf.getvalue())) as z:
        if z.testzip() or {prefix+n: v for n, v in files.items()} != {n: z.read(n) for n in z.namelist()}:
            raise ValueError("Archive failed verification")
    return buf.getvalue()


def assemble():
    def embed(m):
        part = (HERE / (m[1] + ".tex")).read_text(encoding="utf-8").strip()
        return "% ---- " + m[1] + " ----\n" + part + "\n"
    text = INPUT.sub(embed, (HERE / "main.tex").read_text(encoding="utf-8"))
    if re.search(r"\\(?:input|include|includegraphics|bibliography)\s*\{", text):
        raise ValueError("Unresolved input in manuscript")
    keys = re.findall(r"\\bibitem\{(.*?)\}", text)
    cites = {k for s in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text) for k in s.split(",")}
    if len(keys) != len(set(keys)) or cites != set(keys):
        raise ValueError(f"Check reference entries {set(keys) ^ cites}")
    return text.encode()


def supplement():
    files = {"README.md": (BASE / "LEAN.md").read_bytes(),
             "lean-toolchain": (BASE / "lean-toolchain").read_bytes()}
    for kind, n in [("scale", 90), ("deficit", 83)]:
        log_path = SRC / (kind + "_evidence.txt")
        log = log_path.read_text()
        files[log_path.relative_to(BASE).as_posix()] = log_path.read_bytes()
        mods = re.findall(r"^Checking (\w+) ([a-f0-9]{64})$", log, re.M)
        tools = re.findall(r"^([a-f0-9]{64})  (\S+)$", log, re.M)
        if len(mods) != n or len(tools) != 9 or any(
                "Passed " + s not in log for s in ("build", "trace", "control", "export", "rust")):
            raise ValueError(f"Incomplete {kind} record")
        for h, name in tools + [(h, m + ".lean") for m, h in mods]:
            path = (SRC / name).resolve()
            path.relative_to(RESEARCH)
            data = path.read_bytes()
            if sha(data) != h:
                raise ValueError(f"Changed since audit: {path}")
            files[path.relative_to(BASE).as_posix()] = data
    files["SHA256SUMS"] = manifest(files)
    return pack(files, NAME + "-lean/")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=HERE / "build")
    ap.add_argument("--offline", action="store_true")
    args = ap.parse_args()
    files = {}
    tex = assemble()
    with tempfile.TemporaryDirectory() as work:
        doc = Path(work) / "main.tex"
        doc.write_bytes(tex)
        cmd = ["tectonic", "--keep-logs"]
        if args.offline:
            cmd.append("--only-cached")
        subprocess.run(cmd + [doc.name], cwd=work, check=True)
        log = doc.with_suffix(".log").read_text(errors="replace")
        if ISSUE.findall(log):
            raise ValueError("\n".join(ISSUE.findall(log)))
        files[NAME + ".pdf"] = doc.with_suffix(".pdf").read_bytes()
    files[NAME + "-source.zip"] = pack({"main.tex": tex})
    files[NAME + "-lean.zip"] = supplement()
    files[NAME + ".tex"] = tex
    files[NAME + "-SHA256SUMS"] = manifest(files)
    files[NAME + "-complete.zip"] = pack(files, NAME + "/")
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        (args.out / name).write_bytes(data)
        print(name, len(data), sha(data))


if __name__ == "__main__":
    main()
