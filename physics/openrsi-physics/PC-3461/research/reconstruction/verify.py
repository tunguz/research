"""Run the background and BF certificates, symbolic checks and data replays.

The mathematical arguments connecting the checks are in the companion notes.
"""
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent


def run():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for path in ('../spectrum/verify.py','hertz_check.py','reflecting.py',
                 'data.py','einstein.py','current_check.py','radial.py','radial_horizon.py',
                 'growing.py'):
        script=(HERE/path).resolve()
        print('Checking',path, flush=True)
        subprocess.run([sys.executable,'-B',script.name], cwd=script.parent,check=True)
    print('PASS  background and spectral certificates, reconstruction checks and tables')


if __name__=='__main__':
    run()
