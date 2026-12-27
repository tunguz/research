"""Collect a fresh four-stage run, or recheck the saved numerical interfaces."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import lzma
import math
from pathlib import Path
import re
import subprocess
import sys

from joins import ROOT, HERE, A, T, S, R, E, need
from witnesses import digest, required, DATA

PACKAGES=[A,T,S,R,E]
RECEIPT=HERE/'receipt.json'
LOCK=HERE/'evidence.sha256'
RT_OUTPUTS=['inverse/certificate.json','inverse/sharp.xz','inverse/primary.xz',
            'residual/certificate.json','exterior/certificate.json','exterior/leaves.json',
            'geometry/certificate.json','certificate.json']
SPECTRAL=['high','spatial','temporal','blocks','finite','certificate']
TRIAL=['phase','chart','transport','defects','normalization','certificate']


def unique(entries):
    obj=dict(entries)
    need(len(obj)==len(entries),'duplicate JSON key')
    return obj


def read(p):
    return json.loads(p.read_bytes(),object_pairs_hook=unique)


def evidence():
    files={p for root in PACKAGES+[HERE] for p in root.rglob('*')
           if p.suffix in {'.py','.json','.hpp','.cpp','.md','.xz'} and
           not any(q.startswith('.') for q in p.relative_to(root).parts) and p!=RECEIPT}
    files.update((ROOT/'paper/four_stage_audit').glob('*.tex'))
    files.update((ROOT/'output/verification/reduced').glob('*.md'))
    files.update([DATA/'rt/RefA.dat',DATA/'required_stage4.sha256.gz',
                  ROOT/'output/four_stage_final/SHA256SUMS',ROOT/'output/four_stage_final/ASSETS.sha256'])
    files.update(ROOT/name for name in read(E/'dependencies.json'))
    return ''.join(f'{digest(p)}  {p.relative_to(ROOT)}\n' for p in sorted(files)).encode()


def pins(folder,mapping):
    for k,h in mapping.items():
        need(digest(folder/k)==h,k)


def interfaces(fresh=None):
    spec=read(S/'receipt.json')
    pins(ROOT,spec['code_and_inputs'])
    need(spec['result_sha256']==digest(S/'certificate.json') and
         spec['trial_proposals']==read(T/'certificate.json')['sha256']['proposal_list'],'spectral identity')
    retention=read(R/'receipt.json')
    pins(ROOT,retention['inputs'])
    pins(R,retention['reports'])
    need(digest(R/'rebuild.py')==retention['driver'],'Stage 3 driver')
    pins(ROOT,read(E/'dependencies.json'))
    need(len(retention['reports'])==5 and len(read(E/'dependencies.json'))==15,'dependencies')
    for p in [A/'bridge.py',S/'rational.py',E/'verify.py']+[HERE/(k+'.py') for k in
            ['transport','contour','section','leaves','joins','cylinder','test_audit']]:
        subprocess.run([sys.executable,'-E','-s','-B','-S',p],check=True,cwd=ROOT)
    subprocess.run([sys.executable,"-E","-s","-B",HERE/"flux.py"],check=True,cwd=ROOT)
    extra=[] if fresh is None else [fresh/'stage4']
    subprocess.run([sys.executable,'-E','-s','-B','-S',HERE/'rounding.py',*extra],check=True,cwd=E)


def launch(folder,workers):
    folder.mkdir(parents=True,exist_ok=False)
    for key,args in [
        ('tests1',['-m','pytest','-q','-p','no:cacheprovider',A]),
        ('tests2',['-m','pytest','-q','-p','no:cacheprovider',T,S]),
        ('tests3',['-m','pytest','-q','-p','no:cacheprovider',R]),
        ('s1',[A/'rebuild.py','--tree',folder/'stage1','--workers',min(workers,16)]),
        ('s2',[S/'rebuild.py','--out',folder/'stage2','--workers',min(workers,16)]),
        ('s3',[R/'rebuild.py','--workers',min(workers,14)]),
        ('s4',[E/'isolate.py','--rebuild',folder/'stage4','--workers',workers])]:
        print('Starting',key,flush=True)
        with (folder/(key+'.log')).open('xb') as f:
            job=subprocess.run([sys.executable,'-B',*map(str,args)],cwd=ROOT,
                               stdout=f,stderr=subprocess.STDOUT)
        (folder/(key+'.status')).write_text(str(job.returncode)+'\n')
        job.check_returncode()


def aux(log):
    maxima={}
    for mode in ['zero','first']:
        rows=[line for line in log.splitlines() if line.startswith('128 '+mode+' ')]
        need(len(rows)==1,'auxiliary '+mode)
        line=rows[0]
        s=json.loads(line[line.rindex('['):])
        need(len(s)==14 and all(math.isfinite(v) for v in s) and 0<s[6]<13 and 0<s[8]<7,
             'auxiliary maxima '+mode)
        maxima[mode]={'abs_N':s[6],'G':s[8]}
    return maxima


def logs(folder):
    data={}
    for name in ['s1','s2','s3','s4','tests1','tests2','tests3']:
        need((folder/(name+'.status')).read_text().strip()=='0',name+' status')
        data[name]=(folder/(name+'.log')).read_text()
        need('Traceback (most recent call last)' not in data[name],name+' traceback')
    for key,n in [('tests1',55),('tests2',72),('tests3',39),('s4',60)]:
        need(re.search(rf'^{n} passed in ',data[key],re.M) is not None,key+' tests')
    need('PASS_ISOLATED_RT_REBUILD' in data['s1'],'RT proof')
    for name in ['verify','spatial','temporal','high','evolution','finite','close']:
        need(f'Running {name}.py' in data['s2'],name)
    need((R/'receipt.json').read_text() in data['s3'] and 'All 225 integral modes overlap.' in data['s3'],
         'two resolutions and integral cross-check')
    seq=['95698 proposal links, 15 upstream files','PASS_CONDITIONAL_STAGE_4_ENCLOSURES',
         'flow/nodes ','flow/everywhere ','flow/shape_nodes ','flow/prices ','flow/shape ',
         'flow/solve ','flow/local ','All 400 phase tiles and the shape, restart and cut interfaces agree.',
         'boundary/field','boundary/edge','window/profiles','window/transfer','window/close_window',
         'reset/proof','reset/handoff','trapping/proof','exterior/verify','PASS_CONDITIONAL_STAGE_4_ENCLOSURES']
    pos=0
    for item in seq:
        pos=data['s4'].index(item,pos)+len(item)
    return aux(data['s4'])


def earlier(folder):
    one=folder/'stage1/review/rt-independent'
    for name in RT_OUTPUTS:
        decode=lzma.decompress if name.endswith('.xz') else bytes
        need(decode((one/name).read_bytes())==decode((A/name).read_bytes()),name)
    for f in one.rglob('*'):
        if f.suffix in {'.cpp','.py'}:
            need(digest(f)==digest(A/f.relative_to(one)),f)
    for name in ['RefA.dat','RefAplusB.dat.xz']:
        need(digest(folder/'stage1'/DATA.relative_to(ROOT)/'rt'/name)==digest(DATA/'rt'/name),name)
    two=folder/'stage2'
    for root,dest,files in [(two,S,SPECTRAL),(two/'trial',T,TRIAL)]:
        for name in files:
            f=name+'.json'
            need((root/f).read_bytes()==(dest/f).read_bytes(),f)
    current=read(two/'receipt.json')
    pinned=read(S/'receipt.json')
    match=current.pop('python')==pinned.pop('python')
    need(current==pinned,'Stage 2 source and input pins')
    return match


def insert_payload(items,name,h,expected):
    need(name not in items and expected.get(name)==h and re.fullmatch('[0-9a-f]{64}',h),name)
    items[name]=h


def flows(folder):
    four=folder/'stage4'
    flow=read(E/'flow/receipt.json')
    cuts={}
    for k,h in flow['sha256'].items():
        if k.endswith('/cut.json'):
            need(digest(ROOT/'tmp'/k)==h,k)
            cuts['tmp/'+k]=h
        else:
            need(digest(four/k)==h,k)
    need(len(cuts)==33 and len(flow['sha256'])==40,'cut inventory')
    for k,h in flow['outputs'].items():
        if k not in ('paths','launches'):
            need(digest(four/(k+'.json'))==h,k)
    rows=[]
    for name in ['fullpos','fullboth']:
        with (four/(name+'.ndjson')).open() as f:
            rows.extend(json.loads(x,object_pairs_hook=unique) for x in f)
    rows.sort(key=lambda x:(x['tag'],x['group'],x['bin']))
    need(len(rows)==400 and rows==read(E/'flow/paths.json'),'late path coverage')
    return cuts,diagnostics(rows)


def diagnostics(rows):
    summary={}
    for tag in ['p','m']:
        group=[x for x in rows if x['tag']==tag]
        summary[tag]=dict(tiles=len(group),retries=sum(x['retries'] for x in group),
                          negative_strip_misses=sum(x['miss'] is not None for x in group))
    need(summary['m']['negative_strip_misses']==0,'required negative strips')
    return summary


def products(folder,cuts):
    four=folder/"stage4"
    expected={}
    with gzip.open(DATA/'required_stage4.sha256.gz','rt') as lines:
        for line in lines:
            h,k=line.split()
            need(k not in expected,k)
            expected[k]=h
    items={}
    slabs=read(folder/'stage2/trial/defects.json')['slabs']
    for name,n in [('build1/nodes.ndjson',95020),('stencil.ndjson',645)]:
        total=0
        with (four/name).open() as f:
            for line in f:
                k,_,_,_,h,*costs=json.loads(line)
                insert_payload(items,'tmp/'+k,h,expected)
                need(len(costs)==7 and all(type(v) is int and v>=0 for v in costs),k)
                if n==645:
                    _,_,j,i=k.split('/')
                    need(h==slabs[int(i[:-3])]['hashes'][int(j)+2],'Stage 2/4 identity')
                total+=1
        need(total==n,name)
    items.update(cuts)
    need(set(items)==required(items),'proposal coverage')
    h=hashlib.sha256()
    for k in sorted(items):
        h.update((items[k]+'  '+k+'\n').encode())
    local=read(HERE/'witnesses.json')
    need(h.hexdigest()==local['payload_list'] and len(items)==local['files'] and
         Counter(k.split('/')[1] for k in items)==local['counts'],'release identity')
    return h.hexdigest()


def collect(folder,lock):
    maxima=logs(folder)
    match=earlier(folder)
    print('Stage 2 Python version matches archived version:',match)
    cuts,summary=flows(folder)
    logical=products(folder,cuts)
    return record(lock,maxima,summary,logical)


def record(lock,maxima,summary,logical):
    return dict(status='PASS_CONDITIONAL',scope='Reduced theorem with the replacement enclosures and hand arguments',
        evidence_sha256=hashlib.sha256(lock).hexdigest(),component_reports=read(HERE/'joins.json')['reports'],
        tests=dict(rt=55,trial_and_spectral=72,retention=39,escape=60,audit_negative_controls=11),
        comparisons=dict(rt_reports=6,rt_unpacked_arrays=2,trial_reports=6,spectral_reports=6,
            spectral_receipt_except_runtime=True,retention_reports=5,integral_modes=225,
            escape_upstream=15,escape_stage_hashes=7,escape_signed_paths=400,trapping_leaves=994),
        numerical_checks=dict(joins=digest(HERE/'joins.json'),cylinder=digest(HERE/'cylinder.json'),
            archive_comparison=digest(HERE/'witnesses.json')),
        path_diagnostics=summary,fresh_stage4_auxiliary_maxima=maxima,staged_inputs=95698,logical_sha256=logical,
        assumptions=['smooth Cauchy theorem and hand implications in the four reviews and global supplement',
            'correctness of the independent programs, host ABI, rounding and arithmetic libraries'],
        exclusions=['legacy 207-step cold recipe','historical intermediate constants and step counts',
                    'remote archive authentication','formal proof and peer review'])


def saved(lock):
    # The auxiliary statistics can only be regenerated in full mode.
    current=read(RECEIPT)
    maxima=current['fresh_stage4_auxiliary_maxima']
    need(set(maxima)=={'zero','first'} and all(
        set(v)=={'abs_N','G'} and 0<v['abs_N']<13 and 0<v['G']<7 for v in maxima.values()),
        'recorded auxiliary maxima')
    summary=diagnostics(read(E/'flow/paths.json'))
    logical=read(HERE/'witnesses.json')['payload_list']
    need(current==record(lock,maxima,summary,logical),'saved audit receipt')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    opt=ap.add_mutually_exclusive_group()
    opt.add_argument('--new',type=Path,help='run tests and all four independent packages in new scratch space')
    opt.add_argument('--collect',type=Path,help='recheck an existing fresh run including its logs and statuses')
    ap.add_argument('--workers',type=int,default=16)
    ap.add_argument('--write',action='store_true',help='issue local receipt after all comparisons')
    args=ap.parse_args()
    dest=args.new or args.collect
    if args.workers<3 or (args.write and not dest) or not __debug__:
        ap.error('use at least three workers, no -O, and issue only with a complete run')
    start=evidence()
    if not args.write:
        need(start==LOCK.read_bytes() and read(RECEIPT)['evidence_sha256']==digest(LOCK),'source pins')
        saved(start)
    if args.new:launch(args.new.resolve(),args.workers)
    interfaces(dest.resolve() if dest else None)
    need(start==evidence(),'evidence changed during replay')
    if dest:
        observed=collect(dest.resolve(),start)
        if args.write:
            LOCK.write_bytes(start)
            RECEIPT.write_text(json.dumps(observed,indent=2)+'\n')
        need(read(RECEIPT)==observed,'fresh run differs')
        print('PASS_CONDITIONAL fresh comparisons')
    else:
        print('PASS_SAVED_INTERFACES only. Use --new for numerical regeneration.')
