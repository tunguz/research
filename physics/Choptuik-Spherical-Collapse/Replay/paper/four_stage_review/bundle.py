"""Assemble the review packet from the audited tree. Run after checking the inputs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import sys
from zipfile import ZipFile, ZipInfo, ZIP_STORED, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AUDIT = ROOT / 'review/chain-audit'
ESCAPE = ROOT / 'review/escape-independent'
sys.path.insert(0, str(AUDIT))
from witnesses import required, DATA, digest

def need(ok, key):
    if not ok:
        raise ValueError(key)

def read(file):
    return json.loads(file.read_bytes())

def manuscript():
    tex = sorted(HERE.glob('*.tex'))
    art = HERE/'figures'
    overlays = sorted(art.glob('*.tex'))
    need(len(tex) == 9 and len(overlays) == 12, 'manuscript inventory')
    return [*tex, *overlays, *(p.with_suffix('.pdf') for p in overlays),
            art/'sample.py', art/'draw.py', art/'README.md']

def write(archive, key, content):
    path = PurePosixPath(key)
    need(not path.is_absolute() and '..' not in path.parts, key)
    info = ZipInfo(key, (2026, 12, 17, 0, 0, 0))
    info.external_attr = 0o100644 << 16
    info.compress_type = ZIP_STORED if key.endswith(('.gz','.xz')) else ZIP_DEFLATED
    archive.writestr(info, content)

def proposals():
    with gzip.open(DATA/'required_stage4.sha256.gz', 'rt') as lines:
        manifest = {k:h for h,k in (line.split() for line in lines)}
    names = required(manifest)
    for k,h in read(ESCAPE/'flow/receipt.json')['sha256'].items():
        if k.endswith('/cut.json'):
            manifest['tmp/'+k] = h
    hashes = {k:manifest[k] for k in sorted(names)}
    stream = ''.join(f'{h}  {k}\n' for k,h in hashes.items())
    need(hashlib.sha256(stream.encode()).hexdigest()==read(AUDIT/'receipt.json')['logical_sha256'],
         'unexpected set of proposals')
    small = {k for k in names if k.startswith('tmp/stage4-shape/')}
    for kind in ('transfer','proposal'):
        small.update(k for k in read(ESCAPE/f'reset/{kind}.json')['inputs'] if k.startswith('tmp/'))
    need(len(small)==695 and small<=names, 'compact selection')
    return hashes, small

def checked(key, expected):
    b = (ROOT/key).read_bytes()
    payload = gzip.decompress(b) if key.endswith('.gz') else b
    need(hashlib.sha256(payload).hexdigest()==expected, key)
    return b

def pack_large(dest):
    hashes, small = proposals()
    with ZipFile(dest,'x',allowZip64=True) as archive:
        for k,h in hashes.items():
            if k not in small:
                write(archive,k,checked(k,h))
    with ZipFile(dest) as archive:
        need(len(archive.namelist())==len(hashes)-len(small)
             and set(archive.namelist())==hashes.keys()-small, 'supplement inventory')
        for k in archive.namelist():
            raw = archive.read(k)
            need(raw==(ROOT/k).read_bytes(), k)
    print('Checked supplement',len(hashes)-len(small),digest(dest))

def pack_small(dest,pdf):
    hashes, small = proposals()
    files = {}
    for line in (AUDIT/'evidence.sha256').read_text().splitlines():
        h,k = line.split('  ',1)
        need(k not in files and digest(ROOT/k)==h, k)
        files[k] = ROOT/k
    for p in [AUDIT/'evidence.sha256',AUDIT/'receipt.json',*manuscript(),
              *HERE.glob('*.py'),HERE/'README.md',ROOT/'output/verification/inputs/rt/README.md']:
        files[p.relative_to(ROOT).as_posix()] = p
    files['READ-ME-FIRST.md'] = HERE/'README.md'
    files['choptuik-review.pdf'] = pdf
    with ZipFile(dest,'x',allowZip64=True) as archive:
        listing = []
        for k in sorted(files.keys()|small):
            b = checked(k,hashes[k]) if k in small else files[k].read_bytes()
            listing.append(f'{hashlib.sha256(b).hexdigest()}  {k}\n')
            write(archive,k,b)
        write(archive,'REFEREE.sha256',''.join(listing).encode())
    with ZipFile(dest) as archive:
        need(archive.testzip() is None,'compact archive')
    print('Checked compact packet',len(listing),digest(dest))

def pack_tex(dest):
    files = manuscript()
    with ZipFile(dest, 'x') as archive:
        for p in files:
            write(archive, p.relative_to(HERE).as_posix(), p.read_bytes())
    with ZipFile(dest) as archive:
        need(archive.testzip() is None, 'typesetting archive')
    print('Checked TeX archive', len(files), digest(dest))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('destination', nargs='?', type=Path, help='new archive to create')
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--pdf', type=Path, help='pack compact evidence with this PDF')
    mode.add_argument('--latex', action='store_true', help='pack manuscript and illustrations')
    mode.add_argument('--verify-inputs', action='store_true', help='verify unpacked inputs without writing')
    args = cli.parse_args()
    if args.verify_inputs:
        if args.destination:
            cli.error('input verification takes no destination')
        hashes, _ = proposals()
        for k, h in hashes.items():
            checked(k, h)
        print('Verified proposal payloads', len(hashes), read(AUDIT/'receipt.json')['logical_sha256'])
    elif not args.destination:
        cli.error('specify a new archive path')
    elif args.pdf:
        pack_small(args.destination, args.pdf)
    elif args.latex:
        pack_tex(args.destination)
    else:
        pack_large(args.destination)
