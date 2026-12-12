#!/usr/bin/env python3
"""Replay every regular chart certificate with stock Python and a C++17 compiler."""
import argparse
import concurrent.futures
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from certify_point import HERE,POINTS,run_point
sys.path.insert(0,str(POINTS))
from verify_graphs import graph_rows
from pair_certificates import required


def work(task):
    row,full,raw,positive,maximum=task
    index=row["index"]
    kind="full" if full else "diagonal"
    path=HERE/"certs"/kind/f"{index}.json.gz"
    saved=json.loads(gzip.decompress(path.read_bytes()))
    required(saved['point']==index and saved['marginal']==('regenerated_full' if full else 'diagonal'),
             "point/marginal identity differs")
    with TemporaryDirectory() as scratch:
        proposal=Path(scratch)/"proposal.bin";proposal.write_bytes(raw)
        r=run_point(row,full,proposal,saved['clique'],positive,maximum,path,saved)
    required(r['lower']==r['upper'] and r['viable_words']==729,f"incomplete point proof {r}")
    return r


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=min(4,os.cpu_count() or 1))
    parser.add_argument('--index',type=int)
    args=parser.parse_args()
    rows={r['index']:r for r in json.loads((POINTS/'inputs.json').read_text())
          if r['unitary']['kind']!='algebraic' and r['index']!=17 and
          (args.index is None or r['index']==args.index)}
    required(rows and args.jobs>=1,"no regular chart points selected or invalid worker count")
    expected={(i,mode) for i,r in rows.items() for mode in
              (('I/3',) if r['status']=='live_I' else ('diagonal','fresh'))}
    done=set();tasks=[]
    with TemporaryDirectory() as path:
        positive=Path(path)/'positive';maximum=Path(path)/'maximum_clique'
        for src,exe in [(HERE/'positive.cpp',positive),(POINTS/'maximum_clique.cpp',maximum)]:
            subprocess.run([os.environ.get("CXX","c++"),'-std=c++17','-O3',src,'-o',exe],check=True)
        for record,raw in graph_rows():
            key=record['index'],record['marginal']
            if key not in expected:continue
            required(key not in done,"duplicate parameter graph");done.add(key)
            tasks.append((rows[key[0]],key[1]=='fresh',raw,positive,maximum))
        required(done==expected,"one or more graph proposals missing")
        with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
            result=list(pool.map(work,tasks))
    print(f"Verified geometric maxima and all 729 word cones at {len(result)} state/parameter pairs "
          f"across {len(rows)} chart rows.",flush=True)

if __name__=='__main__':main()
