"""Replay exact and coarse tests, check archived results, optionally repeat all solves."""
import argparse
import csv
import math
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def read(name, count=None):
    with (HERE/(name+'.csv')).open() as stream:
        rows = list(csv.DictReader(stream))
    if count is not None:
        assert len(rows) == count, name
    for row in rows:
        for key in row.keys() - {'path','projection'}:
            assert math.isfinite(float(row[key])), (name, key)
    return rows


def one(rows, **kwargs):
    result, = [row for row in rows if all(float(row[k]) == value for k,value in kwargs.items())]
    return result


def check():
    hunt = read('hunt',30)
    odd = read('hunt_odd',12)
    stress = read('hunt_stress',18)
    audit = read('audit_roots',12)
    curves = read('paths')
    folds = read('folds',8)
    crossings = read('crossings',4)
    cuts = read('audit_cut',18)
    mixed = read('audit_projections',36)
    fits = read('audit_tangent',6)
    tuned = read('equator',8)
    assert all(float(row['defect_inf']) < 1.e-6 and float(row['directional_error']) < 1.e-7
               for row in odd)
    for row in cuts + mixed:
        if row['n'] == '44':
            if row['tau'] == '0':
                assert float(row['jump']) < 1.e-8
            else:
                assert abs(float(row['trace_P4'])) > .34
    assert all(float(row['unconstrained']) > .17 for row in fits)
    for tau, depth, sign in [(-6,7.20,-1),(4,6.75,1)]:
        clocks = []
        for j in range(3):
            r = one(hunt, tau=tau, radial=52, root=j)
            ref = one(audit, tau=tau, n=44, root=j)
            clocks.append(float(r['clock']))
            assert float(r['depth']) == float(ref['depth']) == depth
            assert float(r['ein']) < 2.e-5 and float(r['metric']) < 1.e-8
            assert sign*float(r['b4']) > .2 and float(r['jump']) > .16
            for k in ('jump','rms','equator','clock'):
                assert abs(float(r[k])-float(ref[k])) < 2.e-5
            c = -sign*float(ref['trace_P4'])
            assert .35 < c < 6*float(ref['rms'])
            a = one(stress, tau=tau, root=j, n=52)
            b = one(stress, tau=tau, root=j, n=44)
            assert abs(float(a['V2_half'])) > .004
            assert abs(float(a['V2_half'])-float(b['V2_half'])) < 2.e-6
            assert max(float(a[k]) for k in ('flux_diff','gram_diff')) < 2.e-7
        assert clocks[0] < clocks[1] < clocks[2]
        for r in crossings:
            if int(r['tau']) == tau:
                assert r['root'] == {'entrance':'1','through_turn':'2'}[r['path']]
                assert float(r['difference_'+r['root']]) < 2.e-6
        for path in ('entrance','through_turn','other_arm'):
            data = [r for r in curves if int(r['tau'])==tau and r['path']==path]
            assert len(data) >= 4
            assert all(sign*float(r['b4']) > .20 and float(r['jump']) > .14 for r in data)
            assert all(float(r['collocation']) < 2.e-7 for r in data)
            direction = [float(r['tangent']) for r in data]
            if path == 'through_turn':
                assert direction[0] < 0 < direction[-1]
                assert sum(a*b < 0 for a,b in zip(direction,direction[1:])) == 1
            else:
                assert min(direction) > 0
        f = one(folds, tau=tau, radial=52)
        assert float(f['curvature']) > 1 and abs(float(f['tangent'])) < 2.e-7
        assert float(f['jump']) > .28 and float(f['ein']) < 2.e-4
        assert abs(float(f['depth'])-float(one(folds,tau=tau,radial=44)['depth'])) < 1.e-5
        e = one(tuned,tau=tau,radial=52)
        assert max(abs(float(e[k])) for k in ('circle','equator')) < 1.e-8
        assert float(e['jump']) > .46 and abs(float(e['trace_eq'])) > .03
        assert float(e['ein']) < .001 and float(e['metric']) < 1.e-8
        assert abs(float(e['depth'])-float(one(tuned,tau=tau,radial=44)['depth'])) < 1.e-4
        print(f"PASS  tau={tau:+d}   fold D={float(f['depth']):.7f}   "
              f"equatorial match D={float(e['depth']):.7f}   jump={float(e['jump']):.6f}")
    print("PASS  numerical comparisons on archived tables")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solve',action='store_true',help='rebuild all branch tables and seeds')
    parser.add_argument('--plot',action='store_true',help='redraw branches.png')
    args = parser.parse_args()
    scripts = ['quadratic.py','../axes_transfer.py','obstruction.py']
    if args.solve:
        scripts += ['hunt.py --rebuild','trace_branches.py','equator.py','hunt_odd.py',
                    'hunt_stress.py','audit.py','audit_cut.py','audit_roots.py']
    else:
        scripts += ['hunt.py --coarse']
    if args.plot:
        scripts += ['plot.py']
    with TemporaryDirectory() as tmp:
        env = dict(os.environ,OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1',
                   OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',MPLCONFIGDIR=tmp)
        for cmd in scripts:
            print('Running', cmd, flush=True)
            run([sys.executable,'-B',*cmd.split()], cwd=HERE, env=env, check=True)
    check()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
