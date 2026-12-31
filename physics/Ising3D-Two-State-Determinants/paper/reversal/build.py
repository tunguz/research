"""Build the manuscript PDF and portable archives. Python 3.10+ and Tectonic."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED, ZIP_STORED, ZipInfo

ROOT = Path(__file__).resolve().parent
NAME = 'ising-reversal'


def flatten():
    def section(m):
        name = m.group(1) + '.tex'
        return f'% ---- {name} ----\n' + (ROOT / name).read_text(encoding='utf-8').rstrip() + '\n'
    source = (ROOT / 'main.tex').read_text(encoding='utf-8')
    return re.sub(r'^\\input\{([a-z]+)\}$', section, source, flags=re.M)


def write_zip(path, files):
    with ZipFile(path, 'w') as z:
        for name, data in sorted(files.items()):
            info = ZipInfo(name)
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_STORED if name.endswith('.xz') else ZIP_DEFLATED)
    with ZipFile(path) as z:
        if z.testzip() is not None or set(z.namelist()) != set(files):
            raise RuntimeError(f'Invalid archive {path}')
    print(f'{path.name} ({len(files)} files)')


def build(out, offline):
    out.mkdir(parents=True, exist_ok=True)
    paper = flatten()
    with tempfile.TemporaryDirectory() as work:
        wd = Path(work)
        (wd / 'main.tex').write_text(paper, encoding='utf-8')
        cmd = ['tectonic', '--keep-logs'] + (['--only-cached'] if offline else [])
        subprocess.run([*cmd, 'main.tex'], cwd=wd, check=True)
        log = (wd/'main.log').read_text(encoding='utf-8', errors='replace')
        errors = [s for s in log.splitlines() if any(x in s for x in
                  ('Warning:', 'Overfull', 'Missing character:', 'multiply defined', 'undefined references'))]
        if errors:
            raise RuntimeError('\n'.join(errors))
        shutil.copyfile(wd/'main.pdf', out/(NAME + '.pdf'))
        print(next(s for s in log.splitlines() if 'Output written on' in s))
    files = {'single-file/main.tex':paper.encode()}
    for src in [*ROOT.glob('*.tex'), ROOT/'README.md', ROOT/'build.py']:
        files['source/'+src.name] = src.read_bytes()
    write_zip(out/(NAME+'-source.zip'), files)
    supp = ROOT/'supplement'
    if supp.exists():
        assets = {'supplement/'+p.relative_to(supp).as_posix():p.read_bytes()
                  for p in supp.rglob('*') if p.is_file() and
                  not any(part.startswith('.') or part == '__pycache__' for part in p.relative_to(supp).parts)
                  and (p.suffix in {'.py','.md','.cpp','.xz','.tsv','.txt'} or p.name=='SHA256SUMS')}
        if len([k for k in assets if k.endswith('.xz')]) != 9:
            raise ValueError('A compressed certificate or data file is missing')
        write_zip(out/(NAME+'-supplement.zip'), assets)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, default=ROOT/'build')
    ap.add_argument('--offline', action='store_true', help='Only use cached TeX packages')
    args = ap.parse_args()
    build(args.out.resolve(), args.offline)
