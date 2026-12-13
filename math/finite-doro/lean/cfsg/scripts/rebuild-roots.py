#!/usr/bin/env python3
"""Elaborate the two unmodified upstream source files against public imports."""
import hashlib
import os
from pathlib import Path
import subprocess as sp
from lean_setup import write_setup

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / '.lake/verification'
SOURCE = WORK / 'src'
OUTPUT = WORK / 'rebuilt'
PIN = 'b74053fde8c09f763d5537cedc5270ef8a8676b0'
MODULES = {
    'CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo':
        'afdaaaff6d276edc46b5d11115629229da7f3995c81c5e65f20278268a4d186b',
    'CFSG.Statement':
        '19cd521207c08ee503b970b949fa7c243df00d33550e82868c67e9c527bd2fb5',
}


def main():
    os.chdir(ROOT)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    setup_full = WORK / 'Full.setup.json'
    setup_full.unlink(missing_ok=True)
    for name, digest in MODULES.items():
        rel = Path(name.replace('.', '/') + '.lean')
        src = SOURCE / rel
        src.parent.mkdir(parents=True, exist_ok=True)
        data = sp.check_output(['git', '-C', '.lake/packages/cfsg', 'show', f'{PIN}:{rel}'])
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f'Unexpected source digest for {name}')
        src.write_bytes(data)
        print(f'Pinned source {rel} SHA-256 {digest}', flush=True)
        obj = (OUTPUT / rel).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        obj.unlink(missing_ok=True)
        setup = WORK / f'{name}.setup.json'
        # The second upstream root transitively imports the first one.
        write_setup(name, setup, OUTPUT)
        sp.run(['lake', 'env', 'lean', '-j3', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                f'--root={SOURCE}', f'--setup={setup}', '-o', obj, src], check=True)
        print(f'Elaborated {name}', flush=True)
    write_setup('Full', setup_full, OUTPUT)


if __name__ == '__main__':
    main()
