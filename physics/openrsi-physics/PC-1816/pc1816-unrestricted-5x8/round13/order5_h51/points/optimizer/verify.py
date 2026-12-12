#!/usr/bin/env python3
"""Replay the archived optimizer checkpoints at their published rounded parameters."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
GRID=HERE.parents[1]/'grid'
sys.path.insert(0,str(GRID))
from certify_point import run_point

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--discover',action='store_true',help='regenerate algebraic witnesses, requires SciPy and Clarabel')
    ap.add_argument('--positive',type=Path)
    ap.add_argument('--maximum',type=Path)
    args=ap.parse_args()
    checkpoints=json.loads((HERE/'inputs_and_cliques.json').read_text())
    target={(829,'I/3'),(830,'fresh'),(830,'diagonal')}
    if {(r['point']['index'],r['marginal']) for r in checkpoints}!=target or len(checkpoints)!=3:
        raise ValueError('wrong optimizer checkpoints')
    blob=gzip.decompress((HERE/'proposals.bin.gz').read_bytes());size=729*92
    if len(blob)!=len(checkpoints)*size:raise ValueError('wrong graph archive length')
    with tempfile.TemporaryDirectory() as td:
        folder=Path(td)
        positive=args.positive or folder/'positive'
        maximum=args.maximum or folder/'maximum'
        for exe,src,built in [(positive,GRID/'positive.cpp',args.positive),(maximum,HERE.parent/'maximum_clique.cpp',args.maximum)]:
            if built is None:subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        for k,entry in enumerate(checkpoints):
            row=entry['point'];mode=entry['marginal'];data=blob[k*size:(k+1)*size]
            if sha256(data).hexdigest()!=entry['sha256']:raise ValueError('optimizer proposal mismatch')
            path=folder/'graph.bin';path.write_bytes(data)
            dest=HERE/f"{row['index']}-{mode.replace('/','_')}.json.gz"
            saved=None if args.discover else json.loads(gzip.decompress(dest.read_bytes()))
            result=run_point(row,mode=='fresh',path,entry['clique'],positive,maximum,dest,saved)
            if result['lower']!=result['upper'] or result['viable_words']!=729:raise ValueError(str(result))
            print(json.dumps(result),flush=True)
if __name__=='__main__':main()
