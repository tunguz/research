"""Replay the Stage 4 arithmetic controls. Write JSON only on success."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

from nodal import ROOT, FLOW, NEG, require


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--gmp', default=os.environ.get('GMP_PREFIX'), type=Path)
    ap.add_argument('--scratch', type=Path, default=ROOT/'tmp/interval-independent/calls')
    args=ap.parse_args()
    scratch=args.scratch.resolve()
    scratch.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    def call(script, tag=None):
        cmd=[sys.executable,'-B','-S',str(here/(script+'.py'))]
        if tag:
            cmd+=['--scratch',str(scratch/tag)]
            if tag=='ubsan':
                cmd+=['--ubsan']
            if args.gmp and script in ('phase','nodal'):
                cmd+=['--gmp',str(args.gmp.resolve())]
        return json.loads(subprocess.check_output(cmd))
    summary = {}
    for tag in ('optimized','ubsan'):
        for tool in ('annulus','nodal','phase','ranges'):
            data=call(tool,tag)
            require(data.pop('ubsan')==(tag=='ubsan'),tag)
            require(data==summary.setdefault(tool,data),('build mismatch',tool))
    summary['interfaces']=call('interfaces')
    summary['builds']=['optimized','ubsan']
    summary['compiler']=subprocess.check_output(
        [os.environ.get('CXX','c++'),'--version'],text=True).splitlines()[0]
    summary['python']=platform.python_version()
    summary['arch']=platform.machine()
    summary['tested_sources']={
        str(path.resolve().relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()
        for path in [FLOW/p for p in ('everywhere.py','launch.py','solve.py','../trapping/proof.py',
                                      '../trapping/interval.hpp')] +
                    [NEG/p for p in ('early.py','joins.py','run.py','section_clock.py')] +
                    [ROOT/'review/trapping-independent/terminal.py']}
    print(json.dumps(summary,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
