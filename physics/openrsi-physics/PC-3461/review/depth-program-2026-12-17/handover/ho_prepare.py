"""Prepare a scratch folder for the hand-over map: copy the Experiment 1 scripts, patch the copies, build.

The depth-experiment scripts write into their own folder by default and Experiment 1 computes phase
gradients that the hand-over map does not need. This copies them from ../depth-experiments-2026-12-17
into SCRATCH/code (never modifying the originals), applies three small patches and compiles the
long-double shooter into SCRATCH/libexp1shoot.so (used by ho_trace.py) and SCRATCH/exp1rule/build
(used by the Experiment-1-rule re-run).

Patches (string replacements, asserted to apply exactly once):
  exp1_depth.py     EXP1_NOGRAD=1 skips the central-difference phase gradients (not used by the decision);
  exp1_levels.py,
  exp1_analysis.py  NMAX (deepest order) from EXP1_NMAX instead of the fixed 14;
  exp1_analysis.py  census root from EXP1_ROOT, and no census check if the census file is absent.

Run:  python3 ho_prepare.py SCRATCH
"""
import pathlib
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
SRC = HERE.parent.parent / 'depth-experiments-2026-12-17'


def patch(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, (path.name, old[:40])
    path.write_text(s.replace(old, new))


def main():
    scr = pathlib.Path(sys.argv[1])
    code = scr / 'code'
    code.mkdir(parents=True, exist_ok=True)
    for f in ['exp1_shoot.cpp', 'exp1_depth.py', 'exp1_levels.py', 'exp1_analysis.py', 'exp2_limit.py']:
        shutil.copy(SRC / f, code / f)
    for f in HERE.glob('ho_*.py'):
        shutil.copy(f, code / f.name)
    shutil.copy(HERE / 'run_exp1rule.sh', code / 'run_exp1rule.sh')
    patch(code / 'exp1_depth.py', """            hfd = 1e-4*d
            gI = []
            for e in ((1, 0), (0, 1)):""", """            hfd = 1e-4*d
            gI = []
            if os.environ.get('EXP1_NOGRAD'):
                GI[i, k] = (np.nan, np.nan)
                if o[14] < 1.2:
                    break
                continue
            for e in ((1, 0), (0, 1)):""")
    for f in ['exp1_levels.py', 'exp1_analysis.py']:
        patch(code / f, '\nNMAX = 14\n', '\nNMAX = int(os.environ.get("EXP1_NMAX", "14"))\n')
    patch(code / 'exp1_analysis.py', 'ROOT = HERE.parent.parent',
          "ROOT = pathlib.Path(os.environ.get('EXP1_ROOT', str(HERE.parent.parent)))")
    patch(code / 'exp1_analysis.py', """def census_rows(K):
    rows = []""", """def census_rows(K):
    rows = []
    if not (ROOT/'research'/'census_roots.csv.gz').exists():
        return rows""")
    (scr / 'exp1rule' / 'build').mkdir(parents=True, exist_ok=True)
    for out in [scr / 'libexp1shoot.so', scr / 'exp1rule' / 'build' / 'libexp1shoot.so']:
        subprocess.run(['clang++', '-O3', '-std=c++20', '-shared', '-fPIC', str(code / 'exp1_shoot.cpp'),
                        '-o', str(out)], check=True)
    print('prepared', code)


if __name__ == '__main__':
    main()
