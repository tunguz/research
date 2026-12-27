"""Direct rational comparison against every constructed matrix column."""
import argparse
from array import array
from fractions import Fraction as Q
from hashlib import sha256
import json
import lzma
from multiprocessing import get_context
from pathlib import Path
import sys
from time import monotonic

import direct as d


def initialize(name, folder):
    global system, table, low, rows, slots, stream, eta
    system = name
    table = d.ref(d.REF)
    low, rows = d.layout(system)
    slots = {v:k for k,v in enumerate(rows)}
    stream = (folder/'operator.i64').open('rb')
    eta = array('q',(folder/'error.i64').read_bytes())


def column(k):
    size = 8*len(rows)
    stream.seek(size*k)
    src = stream.read(size)
    d.require(len(src)==size,'short input')
    candidate = array('q',src)
    total, peak = d.discrepancy(table, system, low[k], rows, slots, candidate)
    d.require(total<=d.FINE*eta[k],('miss',system,k,low[k],total,peak,eta[k]*d.FINE))
    return k, total, peak, eta[k], sha256(src).digest()


def digest(path, data=None):
    hasher = sha256()
    with path.open('rb') as f:
        if data:
            for check, size in data:
                raw = f.read(size)
                d.require(sha256(raw).digest()==check,'column changed')
                hasher.update(raw)
            d.require(not f.read(1),'extra bytes')
        else:
            while block := f.read(1<<21):
                hasher.update(block)
    return hasher.hexdigest()


def run(name, args):
    d.require(sys.byteorder == 'little' and array('q').itemsize == 8,'ABI')
    path = args.work/name
    _,_,_,L,K = d.CONFIG[name]
    marker = digest(path/'error.i64')
    eta = array('q',(path/'error.i64').read_bytes())
    d.require(len(eta)==L and min(eta)>0,'error budgets')
    d.require((path/'operator.i64').stat().st_size == 8*L*K,'matrix size')
    records = [None]*L
    t = monotonic()
    with get_context('spawn').Pool(args.jobs,initialize,(name,path)) as workers:
        # Start at the dense fourth-field end. Put the most expensive
        # columns first inside each radial band.
        for count, entry in enumerate(workers.imap_unordered(column,range(L-1,-1,-1),chunksize=4),1):
            k = entry[0]
            d.require(not records[k] and entry[3]==eta[k],'mismatched record')
            records[k] = entry
            if count%500==0 or count==L:
                print(name,count,'/',L,'after',round(monotonic()-t),'seconds',file=sys.stderr,flush=True)
    d.require(all(t and t[0]==k for k,t in enumerate(records)),'missing column')
    signature = digest(path/'operator.i64',[(t[4],8*K) for t in records])
    d.require(digest(path/'error.i64')==marker,'budgets changed')
    payload = b''.join((json.dumps(r[:4],separators=(',',':'))+'\n').encode() for r in records)
    packed = args.output/(name+'.jsonl.xz')
    if args.write:
        packed.write_bytes(lzma.compress(payload))
    d.require(lzma.decompress(packed.read_bytes())==payload,'ledger disagrees')
    extreme = max(records,key=lambda t:Q(t[1],t[3]))
    report = dict(status='PASS_ALL_DIRECT',system=name,table=d.HASH,operator=signature,error=marker,
                  ledger=sha256(payload).hexdigest(),outputs=L*K,columns=L,rows=K,
                  max_fraction_column=extreme[0], max_fraction=str(Q(extreme[1],extreme[3]*d.FINE)),
                  max_coordinate=max(t[2] for t in records),max_H_error=max(t[1] for t in records),
                  lattice=d.FINE*d.OUT)
    certificate = args.output/(name+'.json')
    if args.write:
        certificate.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    d.require(json.loads(certificate.read_bytes())==report,'certificate disagrees')
    print(json.dumps(report,sort_keys=True,indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,default=d.ROOT/'tmp/rt-reconstruction')
    parser.add_argument('--output',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--only',choices=d.CONFIG)
    parser.add_argument('--jobs',type=int,default=12)
    args = parser.parse_args()
    for system in ('sharp','primary'):
        if not args.only or args.only==system:
            run(system,args)
