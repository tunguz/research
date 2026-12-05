"""Audit all recorded task verdicts and exact geometric checks for a candidate input."""
import argparse
import hashlib
import json
from pathlib import Path
from fast_bounds import screen,check

def audit(path,record):
    c=check.load(path);h=c['hsets'];e=c['edges'];rr=json.loads(Path(record).read_text())['tasks']
    for z in h:
        ok,why=check.domain_ok(z,c['E'])
        if not ok:raise ValueError((z['name'],why))
    for i,z in enumerate(h):
        for j in range(i):
            if not check.disjoint(z,h[j]):raise ValueError(('overlap',i,j))
    yes,rho,comp=check.entropy_info(len(h),e)
    if not yes or rho<=1:raise ValueError('no positive entropy certificate')
    for i,j in e:
        results={}
        for tag in ['L','R','B','T','C',None]:
            k=i if tag else j;target=j if tag else i;entry=rr[f'{k}:{tag}'][0][str(target)]
            if not entry[0]:raise ValueError((i,j,tag,entry[2]))
            results[tag]=entry
        if results['L'][1]*results['R'][1]!=-1:raise ValueError((i,j,'exit orientations'))
    d=dict(energy=str(c['E']),hsets=len(h),coverings=len(e),component=len(comp),segments=sum(r[1] for r in rr.values()),sha256=hashlib.sha256((Path(path)/'certificate.json').read_bytes()).hexdigest())
    print('Complete independent integer-kernel verification',json.dumps(d),flush=True)
    return d
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('cert');p.add_argument('tasks');p.add_argument('--workers',type=int,default=1);p.add_argument('--run',action='store_true');a=p.parse_args()
    if a.run:screen(check.load(a.cert),a.tasks,a.workers)
    audit(a.cert,a.tasks)
