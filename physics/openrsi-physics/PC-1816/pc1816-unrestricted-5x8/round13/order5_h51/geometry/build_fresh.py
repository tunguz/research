"""Build direct pair witnesses for the H0 rerun state and a supplied clique upper-bound guide."""
import os
os.environ['PC1816_POINT']='H0'
import argparse
import gzip
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
from multiprocessing import get_context
from pathlib import Path
import numpy as np
import build_f3 as base
from fresh_trace import required_pairs
from verify_f3 import FRESH_TARGET

base.I=np.array(FRESH_TARGET,dtype=float)/sum(FRESH_TARGET[:3])

def generate(pair):
    a,b=pair
    out=base.discover(a,b)
    return [a,b,*out]

def refine_record(row):
    a,b,k,s=row
    if k!='?':return row
    k,s=base.adaptive(a,b)
    if k=='?':
        try:k,s=base.cone_dual(a,b)
        except ValueError:pass
    if k=='?':
        ans=base.rescue(a,b)
        if ans:k,s=ans
    return [a,b,k,s]

if __name__=='__main__':
    from collections import Counter
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('guide',type=Path)
    parser.add_argument('witness',type=Path)
    args=parser.parse_args()
    raw=args.guide.read_bytes()
    adj=[int.from_bytes(raw[92*i:92*(i+1)],'little') for i in range(729)]
    clique=json.loads(args.witness.read_text())['clique']
    pos,n=required_pairs(adj,len(clique))
    pos.update((w,w) for w in range(729))
    neg={tuple(sorted(p)) for p in combinations(clique,2)}
    pairs=sorted(pos|neg)
    print(len(pairs),n,flush=True)
    with ProcessPoolExecutor(max_workers=4,mp_context=get_context('fork')) as pool:
        rr=list(pool.map(generate,pairs,chunksize=30))
        hard=[r for r in rr if r[2]=='?']
        print('prelim',Counter(r[2] for r in rr),flush=True)
        for old,new in zip(hard,pool.map(refine_record,hard,chunksize=4)):old[:]=new
    print('final',Counter(r[2] for r in rr),flush=True)
    bad=[(a,b,k) for a,b,k,c in rr if (a,b) in neg and k!='d' or (a,b) in pos and k not in ('p','b')]
    print('mismatches',len(bad),bad[:10])
    doc={'guide':[format(v,'x') for v in adj],'clique':clique,'records':rr}
    (base.OUT/'h0_fresh.json.gz').write_bytes(gzip.compress(json.dumps(doc,separators=(',',':')).encode(),mtime=0))
