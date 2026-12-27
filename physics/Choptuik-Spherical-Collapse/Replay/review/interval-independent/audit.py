"""Run fresh primitive tests in subprocesses. Compare archived JSON only at the end."""
import argparse
import concurrent.futures
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess as sp
import sys
import tempfile

import flint
import numpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SECTIONS = {
    'binary.py':'binary.json', 'signs.py':'signs.json',
    'gauss.py':'gauss.json','balls.py':'balls.json',
    'rt/audit.py':'rt/results.json','linear/audit.py':'linear/results.json',
    'calls/check.py':'calls/receipt.json','serialization/audit.py':'serialization/results.json',
    'supplements/audit.py':'supplements/results.json',
}
ROUTES = ('rt','trial','spectral','retention','escape','trapping','negative')
EXTRA = ('paper/global_cauchy','paper/stage3_graph','paper/stage4_transfer',
         'paper/stage4_mass','paper/stage4_dispersion','review/chain-audit')


def sha(data):
    return sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data,sort_keys=True,separators=(',',':')).encode()


def scope():
    # This is a static inventory. It does not trace dynamic imports.
    inventory = {}
    routes = ['review/'+r+'-independent' for r in ROUTES]
    for folder in routes+list(EXTRA)+['review/interval-independent']:
        paths = sorted(p for p in (ROOT/folder).rglob('*') if p.suffix in
                       {'.c','.cc','.cpp','.h','.hpp','.py'} and p.is_file())
        if not paths:
            raise ValueError('missing source tree: '+folder)
        hashes = {}
        for path in paths:
            raw = path.read_bytes()
            if folder in routes and any(s in raw for s in (b'fast_null',b'osc_incoming')):
                raise ValueError('review legacy reference in '+str(path))
            hashes[str(path.relative_to(ROOT))] = sha(raw)
        inventory[folder] = dict(files=len(paths),sha256=sha(canonical(hashes)))
    dep = ROOT/'review/escape-independent/dependencies.json'
    inputs = json.loads(dep.read_bytes())
    for path,digest in inputs.items():
        if sha((ROOT/path).read_bytes())!=digest:
            raise ValueError('dependency mismatch: '+path)
    names = sorted(k for k in inputs if k.startswith('plan/'))
    expected = ['plan/centre_cone/results/bondi_stage4_'+name for name in
                ('periodic_residual.json.gz','quadratic_profile.json','ray_initial.json','refined_mode.json')]
    if names!=expected:
        raise ValueError('unexpected legacy inputs')
    return dict(code=inventory,escape_dependencies=len(inputs),legacy_inputs=names,
                escape_dependency_file_sha256=sha(dep.read_bytes()))


def main():
    if not __debug__ or sys.byteorder!='little':
        raise SystemExit('Use unoptimized Python on a little-endian host')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--zig',type=Path,help='Zig executable supplying additional Clang code generation')
    ap.add_argument('--gmp',type=Path,help='GMP installation prefix, or set GMP_PREFIX')
    ap.add_argument('--compare',action='store_true',help='require the recorded results and environment')
    ap.add_argument('--jobs',type=int,default=3)
    args = ap.parse_args()
    if args.jobs<1:
        ap.error('jobs must be positive')
    before = scope()
    tmp = ROOT/'tmp/interval-independent'
    tmp.mkdir(exist_ok=True,parents=True)
    out = Path(tempfile.mkdtemp(prefix='run-',dir=tmp))
    print(out,flush=True)
    env = os.environ.copy()
    if args.gmp:
        env['GMP_PREFIX'] = str(args.gmp.resolve())
    env.setdefault('ZIG_GLOBAL_CACHE_DIR',str(tmp/'toolchain/cache'))
    env.setdefault('ZIG_LOCAL_CACHE_DIR',str(tmp/'toolchain/localcache'))
    def test(task):
        script,path = task
        dest = out/path
        dest.parent.mkdir(exist_ok=True,parents=True)
        cmd = [sys.executable,'-B',str(HERE/script)]
        if script=='calls/check.py':
            cmd.extend(['--scratch',str(out/'native')])
        if script=='binary.py' and args.zig:
            cmd.extend(['--zig',str(args.zig.resolve())])
        stream = script in ('binary.py','signs.py','gauss.py','balls.py')
        if stream:
            cmd.extend(['--out',str(dest)])
        result = sp.check_output(cmd,cwd=ROOT,env=env)
        if not stream:
            dest.write_bytes(result)
        data = json.loads(dest.read_bytes())
        if not data or (stream and data.get('status')!='PASS_SCOPED'):
            raise ValueError('incomplete output '+script)
        print('PASS',script,flush=True)
        return path,sha(canonical(data))
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        reports = dict(pool.map(test,SECTIONS.items()))
    examples = sp.check_output([sys.executable,'-B',str(HERE/'diagnostics.py')],cwd=ROOT,env=env)
    (out/'diagnostics.json').write_bytes(examples)
    reports['diagnostics.json'] = sha(canonical(json.loads(examples)))
    print('Out-of-contract examples recorded separately in diagnostics.json.',flush=True)
    if scope()!=before:
        raise ValueError('source inventory changed during audit')
    receipt = dict(status='PASS_PRIMITIVES_CONDITIONAL',scope=before,reports=reports,
                   platform=platform.platform(),python=platform.python_version(),numpy=numpy.__version__,
                   flint=flint.__FLINT_VERSION__,python_flint=flint.__version__,extra_clang=bool(args.zig))
    (out/'receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    if args.compare:
        for p,h in reports.items():
            if sha(canonical(json.loads((HERE/p).read_text())))!=h:
                raise ValueError('report mismatch: '+p)
        if json.loads((HERE/'receipt.json').read_text())!=receipt:
            raise ValueError('receipt or code inventory mismatch')
        print('Matched all reference reports and receipt.')
    print(receipt['status'],flush=True)


if __name__=='__main__':
    main()
