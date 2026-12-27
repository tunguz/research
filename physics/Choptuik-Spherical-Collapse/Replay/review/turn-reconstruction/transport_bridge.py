"""Join a fresh integer Stage 2A evolution to the new optical chart."""
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys

from grid import check, digest

SOURCE=Path(__file__).resolve().parents[1]/'trial-independent'


def build(trial,jobs):
    subprocess.run([sys.executable,'-E','-B','-S',SOURCE/'defects.py',
                    '--backend','decimal','--workers',str(jobs),'--output',trial/'defects.json'],
                   check=True)
    subprocess.run([sys.executable,'-E','-B',SOURCE/'transport.py','--grid','1024',
                    '--defects',trial/'defects.json','--output',trial/'transport.json'],check=True)


def verify(trial):
    def read(k):
        return json.loads((trial/(k+'.json')).read_bytes())
    packet=read('packets/certificate')
    ch=read('chart')
    cert=read('certificate')
    d=read('defects')
    t=read('transport')
    check(t['defects_sha256']==digest(trial/'defects.json') and d['scale']==10**70,
          'evolution input or scale')
    check(t['denominator']==1<<212 and t['tangent_weight_denominator']==1<<14
          and t['grid']==1024 and t['order']==['V','U','V_eta','U_eta'],'terminal units')
    expected=None
    check(len(t['slabs'])==129,'evolution length')
    for i,(a,b,c) in enumerate(zip(d['slabs'],t['slabs'],packet['packet_sha256'],strict=True)):
        check(a['i']==b['i']==i and expected==a['previous_hashes'] and
              len(c)==5 and c==a['hashes'] and b['strict_slack']>0,'evolution '+str(i))
        expected=c
    den=cert['chart_denominator']
    check(den==1<<320,'chart units')
    for name in ('base','tangent'):
        for suffix in ('','y'):
            key=('M' if name=='base' else 'U')+suffix
            limit=t['launch_limits']['launch_'+name+('_y' if suffix else '')]
            check(0<=F(ch['launch'][key],den)<=F(limit),'momentum launch '+key)
            key=('L' if name=='base' else 'V')+suffix
            first=d['slabs'][0][name]['jL'+suffix]
            check(F(packet['launch_abs_numerator'][key],packet['denominator'])<=
                  F(ch['launch'][key],den)<=F(first,d['scale']),'density launch '+key)
    limits=cert['conditional_on_transport']['terminal_hypotheses']
    caps={}
    for key,n in zip(('V','U','Vy','Uy'),t['slabs'][-1]['unscaled'],strict=True):
        x=F(n,t['denominator'])
        check(0<x<F(limits[key]),'terminal cap '+key)
        caps[key]=str(x)
    return dict(strict_slack_min=min(r['strict_slack'] for r in t['slabs']),
                grid=t['grid'],slabs=129,unscaled=caps,limits=limits,
                source_sha256={k:digest(SOURCE/k) for k in ('boxes.py','defects.py','transport.py')})
