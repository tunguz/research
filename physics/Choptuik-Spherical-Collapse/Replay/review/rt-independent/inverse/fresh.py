"""Construct candidates and check the two finite operators in new work directories."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,subprocess,json,sys,lzma
from hashlib import sha256
import numpy as np
import matrix
from matrix import HERE,check

def marshal(directory,tag):
    a=json.loads((directory/'report.json').read_bytes())
    v=np.load(directory/'verified.npy',allow_pickle=False)
    check(v.shape==(a['columns'],6) and v.dtype==np.int64,'proof columns')
    raw=v.astype('<i8',copy=False).tobytes()
    check(sha256(raw).hexdigest()==a['hash'] and a['system']==tag,'digest')
    return a,raw

def save(directory,write=False):
    values={}
    for tag in matrix.SPECS:
        table,raw=marshal(directory/tag,tag)
        values[tag]=table
        target=HERE/(tag+'.xz')
        if write:target.write_bytes(lzma.compress(raw))
        check(lzma.decompress(target.read_bytes())==raw,'different inverse candidate '+tag)
    dst=HERE/'certificate.json'
    text=json.dumps(dict(result='PASS_RECTANGULAR_DEFECTS',**values),indent=2)+'\n'
    if write:dst.write_text(text)
    check(text==dst.read_text(),'inverse record')
    return values

def solve(directory,workers):
    for tag in ['sharp','primary']:
        d=directory/tag
        d.mkdir()
        for name,*args in [('matrix',tag,'--workers',workers),('propose',),('check',tag,'--workers',workers)]:
            subprocess.run([sys.executable,'-B',str(HERE/(name+'.py')),str(d),*map(str,args)],check=True)
        marshal(d,tag)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--workers',type=int,default=20)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    with TemporaryDirectory(prefix='rt-block-')as scratch:
        p=Path(scratch)
        solve(p,args.workers)
        save(p,args.write)
