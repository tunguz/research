"""Choose initial subdivision from a neighboring verified graph and validate its deepest corner pieces."""
import argparse,json
from pathlib import Path
import numpy as np
from fast_bounds import check,init
from resolution import endpoint

def test(src,out,ref):
    c=check.load(src);d=json.loads(Path(src,'certificate.json').read_text());v=check.load(ref)
    old=np.array([list(map(float,h['c'])) for h in v['hsets']]);counts=[1]*len(c['hsets']);bad=[]
    guess=[]
    for i,h in enumerate(c['hsets']):
        j=np.sum((old-np.asarray(h['c'],float))**2,axis=1).argmin()
        g=v['hsets'][j]['segments'];scale=max(np.linalg.norm(np.asarray(h['u'],float)),np.linalg.norm(np.asarray(h['s'],float)))
        if scale<3.0e-7:g=min(24,g)
        guess.append(h['segments'] if h['segments']>1 else min(256,max(1,int(np.ceil(g*1.075)))))
    init(c);cc=check._G
    for i,j in c['edges']:
        for side,sg in [('L',1),('R',-1),('T',1),('B',-1)]:
            k=max(guess[i],counts[i]);cc['ks']=sorted(set([k,min(256,max(k+4,round(k*1.28))),min(256,max(24,round(k*1.9))),256]))
            k=endpoint((i,j,side,sg))[-1];counts[i]=max(counts[i],k or 256)
            if not k:bad.append([i,j,side])
    for i,h in enumerate(d['hsets']):h['segments']=max(h['segments'],counts[i])
    dst=Path(out);dst.mkdir(exist_ok=True);(dst/'certificate.json').write_text(json.dumps(d,indent=1)+'\n');print('corner checks',len(bad),'failures',bad,'sum subdivisions',sum(counts),flush=True)
    return not bad
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('ref');a=p.parse_args();test(a.src,a.out,a.ref)
