"""Check saved ledgers and the exact join. Use rebuild.py for new matrix computations."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
import csv
import json
import lzma
from pathlib import Path
import struct
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
FRESH=['finite/certificate.json','exterior/certificate.json','exterior/boxes.txt',
       'oracle/controls.json','oracle/products.json','join/certificate.json']
for system in ('primary','sharp'):
    FRESH += ['finite/'+system+'.csv.xz','oracle/'+system+'.json','oracle/'+system+'.jsonl.xz']
COMPARISONS=['finite/comparison.json','exterior/comparison.json','exterior/rechecked.txt',
             'exterior/controls.json','join/residual_comparison.json']


def need(x,*why):
    if not x:
        raise ArithmeticError(*why)


def sha(raw):
    return sha256(raw).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


def column_check(base,info,system):
    path=base/'finite'/(system+'.csv.xz')
    keys=info['inputs_and_outputs']
    packed=path.read_bytes()
    raw=lzma.decompress(packed)
    need(sha(packed)==info['ledger'] and sha(raw)==keys['columns.csv'],'finite digest')
    rs=csv.reader(raw.decode('ascii').splitlines())
    need(next(rs)==('i,field,m,n,part,p,mass,H,den,product,compression,matrix'.split(',')),'schema')
    rows=sha256()
    peak=Q(0)
    count=0
    for i,row in enumerate(rs):
        j,f,m,n,c,p,mass,h,den,d,a,b=map(int,row)
        need(i==j and 12<=p<=42 and 0<mass<2**31,'column')
        need(h>0 and den==h*(1<<(50+p)) and min(d,a,b)>=0 and d+a+b<den,'defect')
        rows.update(f'{i},{p},{mass},{den},{d},{a},{b}\n'.encode())
        z=Q(d+a+b,den)
        if z>peak:
            peak,at=z,i
        count+=1
    need(rows.hexdigest()==keys['rows.csv'],'independent products')
    need(count==info['columns']==info['independent_row_comparisons'] and
         peak==Q(info['low_defect']) and at==info['maximum_index'],'finite summary')
    direct=load(base/'oracle'/(system+'.json'))
    need(direct['system']==system and direct['status']=='PASS_ALL_DIRECT' and
         direct['table']==info['tables']['input_sha256'] and
         direct['operator']==keys['operator.i64'] and direct['error']==keys['error.i64'],'operator binding')
    oracle=lzma.decompress((base/'oracle'/(system+'.jsonl.xz')).read_bytes())
    need(sha(oracle)==direct['ledger'] and direct['lattice']==1<<90,'rational digest')
    total=err=0
    fraction=Q(0)
    budget=sha256()
    for i,line in enumerate(oracle.splitlines()):
        j,l1,coordinate,eta=json.loads(line)
        need(i==j and 0<eta<1<<50 and 0<=coordinate<=l1<=eta<<40,'rational enclosure',i)
        budget.update(struct.pack('<q',eta))
        frac=Q(l1,eta<<40)
        if frac>fraction:
            fraction,worst=frac,i
        total,err=max(total,l1),max(err,coordinate)
    need(i+1==count==direct['columns'] and budget.hexdigest()==direct['error'],'rational radii')
    need(direct['rows']==info['output_rows'] and direct['outputs']==count*direct['rows'] and
         direct['max_H_error']==total and direct['max_coordinate']==err and
         Q(direct['max_fraction'])==fraction and direct['max_fraction_column']==worst,'rational summary')
    return dict(low_columns=count,entries=direct['outputs'],fraction_of_budget=str(fraction),
                products_per_order=info['stats']['products'])


def check(base):
    fin=load(base/'finite/certificate.json')
    need(fin['status']=='PASS_BOTH_DIRECTIONS','products')
    result={s:column_check(base,fin['systems'][s],s) for s in ('primary','sharp')}
    need(load(base/'oracle/controls.json')['status']=='PASS_CONTROLS' and
         load(base/'oracle/products.json')['status']=='PASS_PRODUCT_CONTROLS','controls')
    join=load(base/'join/certificate.json')
    cmd=[sys.executable,'-B','-S',HERE/'join/check.py','--root',base]
    if 'conditional' not in join:
        cmd+=['--operators-only']
    need(json.loads(sp.check_output(cmd))==join,'join discrepancy')
    ex=load(base/'exterior/certificate.json')
    for system,cost in result.items():
        x=join['inverse'][system]
        need(x['low_columns']==cost['low_columns'] and
             Q(x['two_pass'])<(319 if system=='primary' else 14),'requested bound')
        cost.update(low_max=x['low_max'],high_max=x['high_max'],norm_upper=x['two_pass'],
                    high_columns=sum(z['count'] for z in ex[system]),
                    boxes=sum(z['boxes'] for z in ex[system]))
    return result


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--results',type=Path,default=HERE)
    p.add_argument('--match',action='store_true',help='also match the saved source and evidence pins')
    args=p.parse_args()
    base=args.results.resolve()
    output=check(base)
    if args.match:
        prior=load(HERE/'certificate.json')
        need(prior['operators']==output,'bounds')
        need(prior['fresh_files']=={k:sha((base/k).read_bytes()) for k in FRESH},'fresh artifacts')
        need(prior['comparisons']=={k:sha((HERE/k).read_bytes()) for k in COMPARISONS},'comparisons')
        for k,v in prior['source'].items():
            need(v==sha((HERE/k).read_bytes()),'program changed',k)
    print(json.dumps(output,sort_keys=True,indent=2))
    print('PASS_SAVED_LEDGERS_AND_JOIN')
