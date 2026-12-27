"""Computational proof for the post-cut signed paths."""
from late import trial
import solve as s
from fractions import Fraction as Q
import os,sys,time,json,argparse,multiprocessing as mp
from pathlib import Path
from nodes import check,HERE,digest

def attempt(task):
    row=trial(task)
    row.pop('seconds',None)
    return row

def run(args):
    s.setup(args.folder)
    poolargs=[]
    groups=json.loads((HERE/'launches.json').read_bytes())
    for i in args.groups:
        tag=i[0];g=int(i[1:])
        eps=groups['positive' if tag=='p' else 'negative'][g]
        for j in range(args.bins):
            poolargs.append((tag,g,j,args.bins,eps,(args.pref,args.suf),False))
    start=time.monotonic()
    with args.output.open('x') as f,mp.get_context('fork').Pool(args.workers) as pool:
        for i,result in enumerate(pool.imap_unordered(attempt,poolargs)):
            f.write(json.dumps(result,separators=(',',':'))+'\n')
            f.flush()
            if (i+1)%10==0 or result['status']!='PASS':
                print(round(time.monotonic()-start,2),i+1,result['group'],result['bin'],result['status'],result.get('exc',result.get('miss')),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('folder',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('groups',nargs='+')
    ap.add_argument('--workers',type=int,default=16)
    ap.add_argument('--bins',type=int,default=4)
    ap.add_argument('--pref',type=int,default=2);ap.add_argument('--suf',type=int,default=4)
    run(ap.parse_args())
