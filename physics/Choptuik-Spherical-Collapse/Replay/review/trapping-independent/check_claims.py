"""Secondary check at prescribed physical stopping cuts.

The standalone proof in derive.py does not read this module or any of the
old trapping files. This test takes just a phase interval and a time from
each published claim. No archived enclosure goes into the computation.
"""
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from tempfile import TemporaryDirectory
import derive as fresh
from derive import need,raw

CLAIMS='e3923fd1a1db1aeb921f59e7b941831124907066649c485d7353dda3a02534f7'


def nearest_decimal(token):
    """The mesh and box records contain normal dyadics or zero."""
    v=Q(token)
    if not v:
        return v
    k=abs(v.numerator).bit_length()-v.denominator.bit_length()
    k-=int(abs(v)<Q(2)**k)
    need(-1022<=k<=1023,'not normal')
    quantum=Q(2)**(k-52)
    return round(v/quantum)*quantum


def requests(groups):
    # The published stream is a shortest round-trip decimal serialization.
    payload=raw.verified(raw.PREF/'trapping/leaves.json',CLAIMS)
    saved=json.loads(payload,parse_float=nearest_decimal)
    need(len(saved)==len(groups)==47,'number of groups')
    ordered={}
    for g,rows in enumerate(saved):
        left=Q(0)
        for row in rows:
            j,d,(_,_,n),k=row[:4]
            need(left==Q(j,d) and j<d and k==int(k) and 0<k<=n and n%128==0,'prescribed cut')
            left=Q(j+1,d)
            for count in (groups[g]['patches'],4 if g<22 else 8):
                need((j+1)*count <= (j*count//d+1)*d,'target crosses a bin')
            # Only the domain is passed on to the evaluator.
            ordered[g,j,d,n,int(k)]=row[5:19]
        need(left==1,'phase gap')
    need(len(ordered)==994,'prescribed domains')
    return ordered


def task(job):
    binary,clock,encoded,key=job
    g,j,d,n,k=key
    data=fresh.prepared(clock,encoded)
    meta=json.loads(encoded)
    grid=(32768,1024,256,6144,2*n)
    stream=raw.payload(data,j,d)
    values=fresh.compute(binary,stream,grid,2*k)
    need(type(values) is list,(key,values))
    m=fresh.parse(values)
    limits=fresh.bounds(meta,data,j,d,m['s_low'])
    return dict(domain=key,mesh=grid,steps=2*k,values=values,
                input=sha256(stream).hexdigest(),bounds=list(map(str,limits)))


def compare(row,claim):
    m=fresh.parse(row['values'])
    e,alpha,slack,s,h,q,*box=claim
    caps=list(map(Q,row['bounds']))
    out={'E':caps[0]-e,'min_S':m['min_s']-s,'min_H':m['min_h']-h,
         'max_abs_q':q-m['max_q'],'alpha':alpha-m['alpha']}
    for i,name in enumerate('sjvq'):
        out[name+'_low']=m[name+'_low']-box[2*i]
        out[name+'_high']=box[2*i+1]-m[name+'_high']
    return out

def comparison_report(rows,entries,identity):
    need(len(rows)==len(entries)==994,'prescribed cover')
    minima={}
    for row,key in zip(rows,entries,strict=True):
        need(row['domain']==key,'domain mismatch')
        discounts=compare(row,entries[key])
        for field,value in discounts.items():
            need(value>=0,('not contained',key,field))
            if field not in minima or value<minima[field][0]:
                minima[field]=(value,key)
    out=fresh.report(rows,identity,comparison=True)
    out['publication_targets_sha256']=CLAIMS
    out['min_inclusion_margins']={k:[fresh.lower_text(v,16),key] for k,(v,key) in minima.items()}
    return out


def main():
    args=fresh.settings(__doc__)
    fresh.read_inputs()
    groups=raw.groups(args.clock)
    identity=raw.bind(args.clock,groups,args.stage4)
    entries=requests(groups)
    with TemporaryDirectory() as home:
        binary=fresh.build(home,args.compiler)
        jobs=[(binary,args.clock,json.dumps(groups[key[0]]),key) for key in entries]
        # Each worker receives just the domain, raw proposals and clock data.
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            rows=list(pool.map(task,jobs))
    for row in rows:
        fresh.put_phase(row,groups,*row['domain'][:3])
    result=comparison_report(rows,entries,identity)
    fresh.finish(args,rows,result,'comparison')


if __name__=='__main__':
    main()

