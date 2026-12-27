"""Minimal isolated rebuild from the compact illustrated review ZIP."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ZIP_PIN = '3d8766866d492b4302e6806047d3626c2fe394dd8b6f76c4944cf37f50da2787'


def isolated(packet, out, jobs):
    root = out/'inputs'
    src = root/'review/trial-reconstruction'
    out.mkdir(parents=True, exist_ok=False)
    for name in ('verify.py', 'assembly.py', 'calculus.py', 'rays/build.py', 'packets/build.py'):
        target = src/name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE/name, target)
    with packet.open('rb') as fp:
        h = sha256()
        for chunk in iter(lambda: fp.read(1 << 20), b''):
            h.update(chunk)
        if h.hexdigest() != ZIP_PIN:
            raise ValueError('expected the illustrated compact review packet')
        fp.seek(0)
        with ZipFile(fp) as archive:
            names = ['output/verification/inputs/rt/RefAplusB.dat.xz',
                     'plan/centre_cone/results/bondi_stage4_refined_mode.json']
            names.extend(f'tmp/stage4-shape/lin/{k}/{i:03}.gz'
                         for i in range(129) for k in range(-2,3))
            for name in names:
                path = root/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(archive.read(name))
            (src/'anchor.json').write_bytes(archive.read('review/trial-independent/anchor.json'))
    subprocess.run([sys.executable, '-E', '-B', '-S', str(src/'verify.py'),
                    '--out', str(out/'results'), '--jobs', str(jobs)], cwd=root, check=True)
    # Only after execution, compare the output to the pinned artifacts.
    for name in ('certificate.json', 'chart.json', 'packets/certificate.json', 'rays/certificate.json'):
        if (HERE/name).read_bytes() != (out/'results'/name).read_bytes():
            raise ValueError('rebuild difference in '+name)
    print('PASS_ISOLATED_CHART. Four output files match byte for byte.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet', type=Path)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--jobs', type=int, default=1)
    opt = p.parse_args()
    isolated(opt.packet, opt.out.resolve(), opt.jobs)
