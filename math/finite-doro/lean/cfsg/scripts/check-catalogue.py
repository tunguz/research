#!/usr/bin/env python3
"""Run a stock checker on the original or factored finite Doro catalogue export."""
import argparse
from datetime import datetime
import json
from pathlib import Path
import runpy
import subprocess as sp
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/'.lake/source'
helpers = runpy.run_path(str(HERE/'source-export.py'))
factor = runpy.run_path(str(HERE/'source-catalogue.py'))
require = helpers['require']
digest = factor['file_hash']


def now():
    return datetime.now().astimezone().isoformat(timespec='seconds')


def check(args):
    source = args.input.resolve()
    dest = args.out.resolve()
    dest.mkdir(exist_ok=True, parents=True)
    log = dest / 'checker.log'
    require(not log.exists() and not (dest/'receipt.json').exists(), 'choose a new output directory')
    tools, env = helpers['toolchain']()
    name = args.checker
    tool = tools / ('nanoda_bin' if name == 'nanoda' else name)
    controls = json.loads((BASE/'exports/controls/toolchain.json').read_text())
    tool_hash = digest(tool)
    require(tool_hash == controls['sha256'][tool.name], 'checker binary changed')
    sha = digest(source)
    if source == factor['SRC'].resolve():
        require(sha == factor['ORIGINAL'], 'original export changed')
    else:
        manifest = json.loads((source.parent/'factor.json').read_text())
        require(sha == manifest['sha256'] and manifest['source_sha256'] == factor['ORIGINAL'],
                'factored export changed')
    options = [*helpers['CHECKS'][name]]
    if name == 'con-ron':
        options = ['--verified', f'--jobs={args.jobs}', '--progress=1000']
    cmd = [tool, *options, source]
    info = dict(started=now(), checker=name, checker_sha256=tool_hash, options=options, sha256=sha,
                original_sha256=factor['ORIGINAL'], target=helpers['TARGETS']['catalogue'][1])
    if name == 'nanoda':
        conf = helpers['nanoda_config'](source)
        conf['num_threads'] = args.jobs
        env['RUST_MIN_STACK'] = str(1 << 30)
        helpers['report'](dest/'nanoda.config', conf)
        info['config'] = conf
        cmd = [tool, dest/'nanoda.config']
    start = time.monotonic()
    with log.open('xb') as f:
        process = sp.Popen(cmd, cwd=dest, env=env, stdin=sp.DEVNULL, stdout=f, stderr=sp.STDOUT)
        info['pid'] = process.pid
        helpers['report'](dest/'inputs.json', info)
        code = process.wait()
    info.update(ended=now(), seconds=round(time.monotonic()-start, 2), exit=code,
                log_sha256=digest(log))
    helpers['report'](dest/'exit.json', info)
    require(code == 0, f'checker failed, see {log}')
    require(digest(tool) == tool_hash and digest(source) == sha, 'checker or input changed')
    helpers['require_acceptance'](name, log)
    helpers['report'](dest/'receipt.json', info)
    print(json.dumps(info, indent=2))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input', type=Path, default=BASE/'factored/catalogue/export.ndjson')
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--checker', choices=helpers['CHECKS'], default='con-ron')
    ap.add_argument('--jobs', type=int, default=6)
    check(ap.parse_args())
