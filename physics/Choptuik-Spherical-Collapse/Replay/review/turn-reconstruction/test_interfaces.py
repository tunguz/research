"""Perturb fresh evidence in memory. No files are modified."""
import argparse
import json
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import chain
from grid import check
import transport_bridge


def run(w):
    count=0
    def reject(fn,msg):
        nonlocal count
        try:
            fn()
        except ValueError as e:
            if msg not in str(e):
                raise
            count+=1
        else:
            raise ValueError('accepted mutation '+msg)

    u=w/'trial'
    receipt=chain.read(w/'certificate.json')
    check(transport_bridge.verify(u)==receipt['trial_transport'],'fresh transport')
    original=Path.read_bytes
    def trial_mutation(name,keys,change,msg):
        src=u/(name+'.json')
        data=chain.read(src)
        row=data
        for part in keys[:-1]:
            row=row[part]
        row[keys[-1]]=change
        fake=json.dumps(data).encode()
        with patch.object(Path,'read_bytes',lambda p: fake if p==src else original(p)):
            reject(lambda:transport_bridge.verify(u),msg)
    trial_mutation('transport',['tangent_weight_denominator'],1<<13,'terminal units')
    trial_mutation('transport',['slabs',128,'unscaled',2],1<<212,'terminal cap Vy')
    trial_mutation('transport',['slabs',71,'strict_slack'],0,'evolution 71')
    trial_mutation('transport',['defects_sha256'],'0'*64,'evolution input')
    trial_mutation('chart',['launch','U'],1<<320,'momentum launch U')
    trial_mutation('chart',['launch','Ly'],1<<320,'density launch Ly')
    # Exercise adjacency separately from the file identity check.
    from hashlib import sha256
    d=chain.read(u/'defects.json')
    t=chain.read(u/'transport.json')
    d['slabs'][87]['previous_hashes'][1]='0'*64
    blob=json.dumps(d).encode()
    t['defects_sha256']=sha256(blob).hexdigest()
    fake={u/'defects.json':blob,u/'transport.json':json.dumps(t).encode()}
    with patch.object(Path,'read_bytes',lambda p: fake[p] if p in fake else original(p)):
        reject(lambda:transport_bridge.verify(u),'evolution 87')
    fresh=[chain.read(w/k) for k in ('trial/certificate.json','window/certificate.json',
           'boundary/certificate.json','templates/certificate.json','flow/flow.json',
           'profiles.json','moving.json')]
    chain.link_inputs(w,*fresh)
    for i,path,msg in [(1,('inputs','-2'),'terminal stencil'),(1,('inputs','weight'),'weight'),
                       (2,('inputs','rt'),'fresh trial files'),(3,('clock_320',1),'clock/optical'),
                       (4,('plus','terminal'),'flow data plus'),(5,('base_terminal',),'base link'),
                       (6,('templates',),'template links')]:
        data=deepcopy(fresh)
        x=data[i]
        for k in path[:-1]:
            x=x[k]
        x[path[-1]]=0
        reject(lambda:chain.link_inputs(w,*data),msg)
    print('PASS',count,'fresh evidence mutations rejected')


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--out',type=Path,required=True)
    run(args.parse_args().out)
