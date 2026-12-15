"""Replay the exterior calculations offline. The two local CSVs are regenerated."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROGRAMS = ('../durkee_reall.py', 'matching.py', 'response.py', 'lift.py',
            'local_seeds.py', 'local_certify.py', 'local.py', 'global_checks.py',
            'bulk_check.py')


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for the certificates.')
    for name in PROGRAMS:
        path = (HERE / name).resolve()
        print('\nRunning', name, flush=True)
        subprocess.run([sys.executable, '-B', str(path)], cwd=path.parent, check=True)
    print('\nPASS  exterior calculations complete')


if __name__ == '__main__':
    main()
