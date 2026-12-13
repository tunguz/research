#!/usr/bin/env python3
"""Restore the two CFSG proofs into a separate Lean import directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / '.lake/verification'
LIB = WORK / 'lib/lean'
DOWNLOADS = WORK / 'downloads'
CACHE = 'https://cfsg-downloads.axiommath.workers.dev/lake'
REV = 'b78a4e29973b8eaa19bd9f951f597338d80ff356'  # only README changed at the pin
MANIFEST = (f'{CACHE}/revisions/AxiomMath/CFSG/pt/x86_64-unknown-linux-gnu/'
            f'tc/leanprover--lean4---v4.36.0/{REV}.modules.jsonl')
DIGEST = '3d9b94948a91d4e99531163b10025b753484a8d7e7781b2d757a5cc06646b67c'
ROOTS = {'CFSG/Statement', 'CFSG/HardMathSupport/Timmesfeld/Proving/SporadicOuterLeTwo'}
INDEX = ROOT / 'scripts/upstream-index.txt'


def selected():
    path = WORK / 'modules.jsonl'
    if not path.is_file():
        sp.run(['curl', '-fsSL', '--retry', '3', '-o', str(path), MANIFEST], check=True)
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise SystemExit(f'Unexpected manifest hash at {path}')
    lines = data.splitlines()
    rows = []
    for pair in INDEX.read_text().split():
        lo, hi = map(int, pair.split('-'))
        rows.extend(map(json.loads, lines[lo:hi]))
    names = {row[1].casefold() for row in rows}
    if len(names) != 60929 or len(names) != len(rows) or not ROOTS.issubset({row[1] for row in rows}):
        raise SystemExit('Invalid upstream index')
    return rows


def restore(rows, args):
    check = WORK / 'checkhash'
    sp.run(['cc', '-Wall', '-Wextra', '-O3', 'scripts/CacheHash.c', '-o', check], check=True)
    def bad_files(files):
        return set(sp.run([check], input=''.join(f + '\n' for f in files),
                          text=True, check=True, cwd=DOWNLOADS, stdout=sp.PIPE).stdout.splitlines())
    bad = bad_files([f for _, _, f in rows])
    if bad:
        for _ in range(4):
            print('Fetching', len(bad), 'artifacts', flush=True)
            cfg = ''.join(f'url = "{CACHE}/artifacts/AxiomMath/CFSG/{f[:-5]}.art"\n'
                          f'output = "{f}"\n' for f in sorted(bad))
            sp.run(['curl', '-Z', '--parallel-max', str(args.parallel), '--connect-timeout',
                    '15', '--max-time', '180', '-fsSL', '-K', '-'], input=cfg, text=True, cwd=DOWNLOADS)
            bad = bad_files(bad)
            if not bad:
                break
        if bad:
            raise SystemExit(f'{len(bad)} missing or corrupt files, e.g. {sorted(bad)[:4]}')
    print(f'{len(rows)-len(bad)} of {len(rows)} archive hashes verified', flush=True)
    return rows


def unpack(rows, args):
    # leantar can require a large stack for CFSG certificates.
    os.environ.update(RUST_MIN_STACK=str(1 << 30), RAYON_NUM_THREADS=str(args.jobs))
    leantar = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip()) / 'bin/leantar'
    for i in range(0, len(rows), 500):
        batch = rows[i:i+500]
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            specs = []
            for dep, mod, file in batch:
                bases = [str(Path(tmp, sub, mod).parent) for sub in ['lean', 'ir']]
                for d in bases:
                    Path(d).mkdir(exist_ok=True, parents=True)
                specs.append(dict(file=str(DOWNLOADS / file), base=bases, hash=dep))
            sp.run(['sh', '-c', 'ulimit -s hard 2>/dev/null || ulimit -s "$(ulimit -Hs)"\nexec "$@"',
                    'sh', leantar, '-x', '-j', '-'], input=json.dumps(specs), text=True, check=True)
            for _, mod, _ in batch:
                base = Path(tmp, 'lean', mod)
                (LIB / mod).parent.mkdir(exist_ok=True, parents=True)
                # Publish .olean last, so an interrupted restore is resumable.
                suffixes = ['.ir.sig', '.ir']
                if mod in ROOTS:
                    suffixes.extend(['.olean.server', '.olean.private'])
                for ext in suffixes + ['.olean']:
                    src = Path(str(base) + ext)
                    src.replace(LIB / (mod + ext))
        print(f'Unpacked {i+len(batch)}/{len(rows)}', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parallel', type=int, default=32, help='concurrent curl transfers')
    ap.add_argument('--jobs', type=int, default=5, help='decompression workers')
    ap.add_argument('--refresh', action='store_true', help='replace previously extracted objects too')
    args = ap.parse_args()
    os.chdir(ROOT)
    DOWNLOADS.mkdir(exist_ok=True, parents=True)
    rows = selected()
    if not args.refresh:
        def complete(mod):
            parts = ['.olean', '.ir', '.ir.sig']
            if mod in ROOTS:
                parts.extend(['.olean.server', '.olean.private'])
            return all((LIB / (mod + ext)).is_file() for ext in parts)
        rows = [r for r in rows if not complete(r[1])]
    if rows:
        unpack(restore(rows, args), args)
    print('Cache directory:', LIB)


if __name__ == '__main__':
    main()
