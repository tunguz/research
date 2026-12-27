"""Check a late-flow guard trace without loading the implementation.

Each accepted entry must have a strict error margin, the right phase
restriction and a matching peak in the pinned path summary. This checks
the comparisons on the reported data, not the computation of the maxima.
"""
import argparse
import csv
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path

from check_bounds import ROOT, MANIFEST, PIN, check


def pinned():
    raw = (ROOT/MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == PIN, 'manifest')
    pins = {k:v for v,k in (r.split(maxsplit=1) for r in raw.decode().splitlines())}

    def read(name):
        key = 'review/escape-independent/'+name+'.json'
        payload = (ROOT/key).read_bytes()
        check(sha256(payload).hexdigest()==pins[key], key)
        return json.loads(payload)

    return read('flow/paths'),read('trapping/atlas')['groups']


def dyadic(token):
    v = float.fromhex(token)
    check(isfinite(v) and v.hex()==token, 'binary64 encoding')
    return Q(v)


def audit(rows):
    paths,atlas = pinned()
    edges = [Q(k,64) for k in (15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536)]
    total, retried, worst, where = 0, {1:0,2:0}, Q(0), None
    splits = {}
    for spec in paths:
        tag, g, b, bins = (spec[k] for k in ('tag','group','bin','bins'))
        plus = tag == 'p'
        lo,hi = map(Q,atlas[g]['x']) if plus else edges[g:g+2]
        left,right = (Q(3,16),Q(3,8)) if not plus and g==0 else (lo,hi)
        start = lo//8 if plus else 0
        prefix = 240 if plus else 120
        suffix = atlas[g]['N'] if plus else (320 if g<3 else 275 if g<5 else 230)
        check(left <= lo < hi <= right, 'prefix domain')
        part,parts = (left-8*start)/(right-left), (8 if plus else 24)/(right-left)
        check(part.denominator==parts.denominator==1, 'prefix restriction')
        peak, failures, split = Q(0), 0, False
        for i in range(prefix+suffix):
            sub = 2 if i<prefix else 4
            retry_guard = None
            for attempt in range(8):
                a,c,k,key,u,v,n,rc,guard,err = next(rows)
                check((a,int(c),int(k))==(tag,g,b), 'path order')
                u,v,n,rc = map(int,(u,v,n,rc))
                check(n==sub and 0<=u<v, 'partition or time subdivision')
                if i<prefix:
                    check((key,u,v)==(f'{tag}start{start}:{i}',part,parts),'prefix')
                else:
                    j = i-prefix
                    if plus:
                        check(v in (bins,bins//2), 'suffix subdivision')
                        halved = (v==bins//2)
                        check((halved or not split) and
                              splits.setdefault((g,j),halved)==halved, 'shared patch')
                        split = halved
                        check(key==f'p{g}.{b//v}:{j}' and u==b%v, 'positive suffix')
                    else:
                        check((key,u,v)==(f'm{g}:{j}',b,bins), 'negative suffix')
                guard,err = dyadic(guard),dyadic(err)
                check(guard>0 and err>=0, 'nonnegative guard data')
                if retry_guard is not None:
                    check(guard==retry_guard,'retry guard')
                if rc==0:
                    check(err<guard, 'accepted error exceeds guard at '+key)
                    peak = max(peak,err)
                    ratio = err/guard
                    if ratio>worst:
                        worst,where = ratio,(tag,g,b,key)
                    total += 1
                    break
                check(rc in (1,2) and plus, 'unexpected rejection')
                failures += 1
                retried[rc] += 1
                if rc==2:
                    check(err>=guard, 'invalid rejection')
                    retry_guard = Q(float(max(err,guard)*Q(3,2)))
                else:
                    check(sub<16,'subdivision exhaustion')
                    sub *= 2
                    retry_guard = guard
            else:
                raise ValueError('retry exhaustion')
        if plus:
            check(atlas[g]['patches']==1+int(split), 'terminal patch')
        check(peak==Q(spec['peak'][8]) and failures==spec['retries'], 'summary peak or retries')
    check(next(rows,None) is None and len(paths)==400 and total==146492, 'schedule length')
    print(total,'accepted charts on',len(paths),'paths. Rejections by code',retried)
    print('Largest accepted error / guard <=', -(-worst*10**12//1),'* 10^-12 at',where)
    print('PASS given the logged maxima. No interval solver was loaded.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('trace', type=Path)
    args = ap.parse_args()
    with gzip.open(args.trace,'rt',encoding='ascii') as stream:
        check(stream.readline().strip() ==
              'branch,group,bin,chart,part,parts,subdivisions,return_code,guard,max_error',
              'CSV columns')
        audit(csv.reader(stream))
