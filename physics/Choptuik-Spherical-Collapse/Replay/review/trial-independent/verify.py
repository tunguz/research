"""Rebuild the complete residual enclosure in an otherwise empty directory."""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODE = 'plan/centre_cone/results/bondi_stage4_refined_mode.json'
REFERENCE = 'output/verification/inputs/rt/RefAplusB.dat.xz'
PACKETS = 'tmp/stage4-shape/lin'
SCRIPTS = ('boxes.py', 'chart.py', 'phase.py', 'defects.py', 'transport.py')
M = '100.15346556405219474910905'
LIMIT = '6.206e-16'
COLUMNS = ('V', 'U', 'V_eta', 'U_eta')


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decimal(q, up=True, places=47):
    need(q >= 0, 'nonnegative bound required')
    val = q * 10**places
    a = (val.numerator + (val.denominator-1 if up else 0)) // val.denominator
    return str(a//10**places) + '.' + str(a % 10**places).zfill(places)


def combine(chart, defects_bytes, traj):
    """The joins for a live build. This arithmetic alone cannot certify input files."""
    data = json.loads(defects_bytes)
    need(traj['defects_sha256'] == sha(defects_bytes), 'defect table changed')
    need(chart['trial_m'] == M and chart['rt_error_exponent'] == 277, 'target')
    need(0 <= Q(chart['abs_normalized_time']) < 1, 'terminal slab')
    need(len(data['slabs']) == len(traj['slabs']) == 129, 'coverage')
    need(traj['denominator'] == 1 << 212 and traj['tangent_weight_denominator'] == 1 << 14,
         'transport units')
    need(tuple(traj['order']) == COLUMNS, 'gain order')
    for i, (row, tube) in enumerate(zip(data['slabs'],traj['slabs'],strict=True)):
        need(row['i']==i==tube['i'] and tube['strict_slack'] > 0, 'strict inclusion')
        need(len(row['hashes'])==5 and len(tube['unscaled'])==4, 'multiplicity')
        need(row['previous_hashes']==(data['slabs'][i-1]['hashes'] if i else None), 'seam')
        if i in (0,128):
            for j, h in enumerate(row['hashes']):
                need(chart['input_sha256'][f'{j-2}/{i:03}']==h, 'proposal mismatch')
    need(set(traj['launch_limits']) == {'launch_base','launch_tangent',
                                       'launch_base_y','launch_tangent_y'}, 'launch cases')
    for k, ceiling in traj['launch_limits'].items():
        need(0 <= Q(chart[k]) <= Q(ceiling), 'launch bound '+k)
    need(chart['input_sha256']['mode'] ==
         '02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018', 'mode')
    total = Q(chart['nominal'])
    need(total >= 0, 'nominal bound')
    terms = {}
    for k, num in zip(COLUMNS, traj['slabs'][-1]['unscaled'],strict=True):
        e = Q(num, traj['denominator'])
        gain = Q(chart['gain_'+k])
        need(e >= 0 and gain > 0, 'negative input')
        terms[k] = {'sup_error_up':decimal(e), 'gain_up':chart['gain_'+k],
                    'cost_up':decimal(e*gain)}
        total += e*gain
    slack = Q(LIMIT)-total
    need(slack>0, 'trial inequality failed')
    return dict(result='PASS_GIVEN_RT', norm='sqrt(|f(0)|^2 + integral_0^1 |f_x|^2 dx)',
                claim='||(A-m)D||_H < '+LIMIT, m=M, rt_radius='2^-277',
                nominal_up=chart['nominal'], terms=terms,
                total_up=decimal(total), clearance_down=decimal(slack,False),
                total_exact_upper_fraction=str(total), radial_cells=traj['grid'],
                slabs=len(traj['slabs']), candidates=5*len(data['slabs']),
                assumptions=['RT solution, weighted correction, regularity and echo identities',
                             'continuum derivation in the accompanying notes',
                             'Python integer arithmetic, decimal, NumPy integer operations and Arb'])


def stage(temp, archive):
    """Stage the input allowlist. No imports or generated proof reports are copied."""
    code = temp/'review/trial-independent'
    code.mkdir(parents=True)
    for script in SCRIPTS:
        shutil.copyfile(HERE/script, code/script)
    for name in (MODE, REFERENCE):
        (temp/name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/name, temp/name)
    if archive:
        with archive.open('rb') as f:
            need(hashlib.file_digest(f,'sha256').hexdigest() ==
                 '185b81901c7f07fc887e1f2ec70d3e5656515e660f7f49fc33d1ff8115676081',
                 'upstream.zip identity')
    ids = []
    def copy(get):
        for j in range(-2,3):
            (temp/PACKETS/str(j)).mkdir(parents=True)
            for i in range(129):
                name=f'{PACKETS}/{j}/{i:03}.gz'
                data = get(name)
                ids.append(sha(gzip.decompress(data))+'  '+name)
                (temp/name).write_bytes(data)
    if archive:
        with zipfile.ZipFile(archive) as z:
            copy(z.read)
    else:
        copy(lambda name: (ROOT/name).read_bytes())
    return code, ids


def build(out, archive=None, workers=6, backend='decimal', grid=1024, bits=384):
    need(workers>0 and backend in ('decimal','flint'), 'configuration')
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='trial-',dir=out) as d:
        temp = Path(d)
        code, ids = stage(temp, archive)
        def run(script, *args, isolated=False, capture=None):
            print('Running', script, *args, flush=True)
            cmd = [sys.executable,'-E','-s','-B']+(['-S'] if isolated else [])
            cmd += [str(code/script), *map(str,args)]
            if capture:
                with (out/capture).open('xb') as f:
                    subprocess.run(cmd, cwd=temp, check=True, stdout=f)
            else:
                subprocess.run(cmd, cwd=temp, check=True)

        run('defects.py','--workers',workers,'--backend',backend,'--output',out/'defects.json',
            isolated=(backend=='decimal'))
        run('phase.py', isolated=True, capture='phase.json')
        run('chart.py','--bits',bits, capture='chart.json')
        run('transport.py','--grid',grid,'--defects',out/'defects.json','--output',out/'transport.json')
        raw = (out/'defects.json').read_bytes()
        chart = json.loads((out/'chart.json').read_bytes())
        traj = json.loads((out/'transport.json').read_bytes())
        for row in json.loads(raw)['slabs']:
            for k,h in enumerate(row['hashes']):
                need(ids[129*k+row['i']].split()[0]==h,'staged proposal mismatch')
        result = combine(chart,raw,traj)
        result['defect_backend']=backend
        result['chart_precision']=bits
        result['sha256'] = {name:sha((code/name).read_bytes()) for name in SCRIPTS}
        result['sha256'][Path(__file__).name]=sha(Path(__file__).read_bytes())
        result['sha256']['proposal_list']=sha(('\n'.join(ids)+'\n').encode('ascii'))
        for name in ('chart.json','phase.json','transport.json','defects.json'):
            result['sha256'][name]=sha((out/name).read_bytes())
    (out/'certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['result'],result['total_up'],'<',LIMIT,flush=True)
    return result


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path,help='a new directory')
    p.add_argument('--archive',type=Path,help='use upstream.zip instead of raw packets')
    p.add_argument('--workers',type=int,default=6)
    p.add_argument('--backend',choices=['decimal','flint'],default='decimal')
    p.add_argument('--grid',type=int,default=1024)
    p.add_argument('--bits',type=int,default=384)
    a=p.parse_args()
    build(a.out,a.archive,a.workers,a.backend,a.grid,a.bits)
