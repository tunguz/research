"""Build every optical column. Inputs are the freshly reconstructed RT rays."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

import numpy as np
from optical import UNIT, BANDS, knot, root

LIMITS = tuple(map(F,('3.039e-15','3.949e-7','1.317e-4','.013717',
                      '1.144e-10','1.407e-9','3.949e-7')))


def check(c, what):
    if not c:
        raise ValueError(what)


def write(path,d):
    path.write_text(json.dumps(d,sort_keys=True,indent=2)+'\n')


def worker(path):
    i,b = path
    data = json.loads(b)
    check(type(data['i']) is int and data['i']==i,'index')
    for name in ('q2','q4','nu','c'):
        a,e = data[name]
        check((len(a),len(e)) == ((1,1) if name in ('nu','c') else (769,4)),'size')
        check(all(type(t) is int for t in a+e) and min(e)>=0, 'integers')
    out,err,bands,radii = knot(data)
    return i,np.array(out,dtype='<f8').T,err,bands,radii


def build(rays,out,jobs):
    cert = json.loads((rays/'certificate.json').read_text())
    check((cert['bits'],cert['degree'],cert['knots'])==(224,768,1024),'ray convention')
    stream = [(i,(rays/f'{i:04d}.json').read_bytes()) for i in range(1024)]
    check(sha256(b''.join(b for _,b in stream)).hexdigest()==cert['sha256'],'rays')
    out.mkdir(parents=True,exist_ok=False)
    packet = np.empty((1024,257,81),dtype='<f8')
    records = []
    with ProcessPoolExecutor(max_workers=jobs) as pool,(out/'columns.jsonl').open('w') as log:
        for i,a,err,bands,radii in pool.map(worker,stream):
            check(i==len(records),'order')
            packet[i]=a
            log.write(json.dumps([i,radii],separators=(',',':'))+'\n')
            errors = [root(sum(t*t for t in col)) for col in zip(*radii,strict=True)]
            records.append([err,*bands,*errors])
            if (i+1)%128==0:
                print(i+1,'of 1024',flush=True)
    check(len(records)==1024,'count')
    tops = [max(row) for row in zip(*records)]
    for j,limit in enumerate(LIMITS):
        check(F(tops[j],UNIT)<limit,(j,F(tops[j],UNIT),limit))
    for key,start,stop in (('spatial',0,81),('spatial_tail',81,257)):
        path = out/(key+'.npy')
        np.save(path,np.ascontiguousarray(packet[:,start:stop]))
        check(np.load(path,allow_pickle=False).tobytes()==packet[:,start:stop].tobytes(),'readback')
    names = ('spatial.npy','spatial_tail.npy','columns.jsonl','knots.jsonl')
    (out/'knots.jsonl').write_text(''.join(json.dumps([i,*row],separators=(',',':'))+'\n'
                                          for i,row in enumerate(records)))
    result = dict(error=str(F(tops[0],UNIT)),bands=[str(F(n,UNIT)) for n in tops[1:7]],
                  splits=[str(F(n,UNIT)) for n in tops[7:]],units=UNIT,rays=cert['sha256'],
                  knots=1024, columns=1024*81, bands_exclusive=BANDS,
                  argmax=[row.index(max(row)) for row in zip(*records)],
                  sha256={name:sha256((out/name).read_bytes()).hexdigest() for name in names})
    write(out/'certificate.json',result)
    print([t/UNIT for t in tops],result['argmax'])


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rays',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--jobs',type=int,default=12)
    build(**vars(parser.parse_args()))
