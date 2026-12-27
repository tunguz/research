"""Fresh non-Arb flow premises, using the separate negative-sweep verifier."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import file_digest
import json
import multiprocessing
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
UP = HERE.parent/'negative-independent'
sys.path.insert(0, str(UP))
import defects as d
import make_nodes as nodes
import run as driver


def call(*args):
    subprocess.run(args, check=True)


def setup(w, gmp):
    flags = ['clang++', '-std=c++20', '-O3']
    includes = ['-isystem', gmp/'include', f'-L{gmp}/lib', f'-Wl,-rpath,{gmp}/lib'] if gmp else []
    call(*flags, *includes, UP/'node_costs.cpp', '-lgmpxx', '-lgmp', '-o', w/'cost')
    call(*flags, '-ffp-contract=off', UP/'ranges.cpp', '-lz', '-o', w/'ranges_gen')
    driver.build(w)


def build(w, jobs, gmp, split):
    w.mkdir(parents=True, exist_ok=False)
    setup(w, gmp)
    raw = ROOT/'tmp'
    # Reflect only the node names for the positive stencil. Keep the actual
    # packet bytes and the order theta=0,1/8,...,1. Only launch changes sign.
    reflected = w/'reflect'
    for k in range(9):
        here = reflected/'stage4-late'/str(-453000000*k)/'0'
        here.mkdir(parents=True)
        for i in range(129):
            f = f'{i:04}.gz'
            shutil.copyfile(raw/'stage4-late'/str(453000000*k)/'0'/f, here/f)
    for target, tree, modes in (('minus', raw, ('pred','cut','base')),
                                ('plus', reflected, ('cut',))):
        work = w/target
        work.mkdir()
        d.SCHEDULE = {k:129 for k in modes if k != 'base'}
        d.RAW = tree
        d.PROFILES = d.profiles()
        d.ALIAS = d.constants()
        index = [(name,i) for name in d.SCHEDULE for i in range(129)]
        tasks = [(name,f) for name,i in index for f in d.locations(name,i)]
        ctx = multiprocessing.get_context('fork')
        with ctx.Pool(jobs,nodes.start,(w/'cost',tree)) as pool:
            data = list(pool.imap(nodes.cost,tasks,chunksize=2))
        print(target,len(data),'fresh nodal vectors',flush=True)
        d.INPUT = {x[0]:x[1:] for x in data}
        d.require(len(d.INPUT)==len(tasks),'node cover')
        price = {name:[None]*129 for name in d.SCHEDULE}
        if 'pred' in modes:
            price.update(shape=[None]*129,mass=[None]*129)
        with ctx.Pool(jobs) as pool:
            for name,j,cost,shape,mass in pool.imap(d.calc,index,chunksize=2):
                price[name][j] = cost
                if name=='pred':
                    price['shape'][j],price['mass'][j] = shape,mass
        if target == 'plus':
            # The launch evaluation in the upstream proof uses -U*theta.
            d.PROFILES = [(a,-b,c) for a,b,c in d.PROFILES]
        price['launch'] = d.launch()
        (work/'defects.json').write_text(json.dumps(price,separators=(',',':'))+'\n')
        (work/'raw.json').write_text(json.dumps({k:[d.INPUT[f][3] for i in range(129)
                    for f in d.locations(k,i)] for k in d.SCHEDULE})+'\n')
        for mode in modes:
            call(w/'ranges_gen',tree,work/'ranges',mode,str(jobs),str(split))
    sweeps(w,split)


def sweeps(w,split):
    def sweep(key):
        name = 'cut' if key in ('plus','minus') else key
        sub = w/('plus' if key=='plus' else 'minus')
        dta = json.loads((sub/'defects.json').read_bytes())
        buf,n = driver.plan(dta,w,name,-1,split)
        (w/(key+'.plan')).write_bytes(buf)
        tag = 'central' if key in ('zero','first','small') else name
        call(w/'integrate',name,sub/'ranges'/(tag+'.bin'), w/(key+'.plan'),
             w/key,str(n),str(split),'-')
        print('accepted',key,flush=True)

    def early():
        for name in ('zero','first','small'):
            sweep(name)
    with ThreadPoolExecutor(5) as pool:
        jobs = [pool.submit(sweep,k) for k in ('pred','base','plus','minus')]
        early()
        for job in jobs:
            job.result()
    collect(w,split)


def collect(w,split):
    def pin(f):
        with f.open('rb') as stream:
            return file_digest(stream,'sha256').hexdigest()
    counts = dict(pred=2,plus=3,minus=3,zero=1,first=1,small=2,base=3)
    out = {'splits':split, 'cells':1024,'slabs':129,
           'upstream':{f:pin(UP/f) for f in ('run.py','defects.py','make_nodes.py','node_costs.cpp',
                    'ranges.cpp','integrate.cpp','kernel.hpp','bounds.hpp')},
           'raw':{s:pin(w/s/'raw.json') for s in ('plus','minus')},
           'defects':{s:pin(w/s/'defects.json') for s in ('plus','minus')},
           'ranges':{str(f.relative_to(w)):pin(f) for f in w.glob('*/ranges/*.bin')}}
    d.require(len(out['ranges'])==5,'range streams')
    for key,n in counts.items():
        traces = driver.decode(w/(key+'.trace'),25 if key in ('zero','first') else 17)
        rows = driver.decode(w/(key+'.end'),2050)
        d.require(len(rows)==n and len(traces)==129*split,'wrong shape')
        scale = driver.A**2 if key=='small' else driver.PD if key=='pred' else F(1)
        for r in rows:
            d.require(all(0 <= x <= r[i%2] for i,x in enumerate(r)),'column maxima')
        d.require(all(0 <= t[1] < t[0] and F(t[9])>F('.21') and t[10]<7 and
                      t[11]<13 and t[12]<30 and t[13]<170 for t in traces),'domain')
        peaks = [max(map(F,r[:2]))/(scale if i==0 else 1) for i,r in enumerate(rows)]
        print(key, list(map(float,peaks)),flush=True)
        out[key] = dict(peaks=list(map(str,peaks)),terminal=pin(w/(key+'.end')),
                        plan=pin(w/(key+'.plan')),
                        guard_min=str(F(min(t[0] for t in traces))),
                        used_max=str(F(max(t[1] for t in traces))),
                        trace=pin(w/(key+'.trace')))
    (w/'flow.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--jobs',default=12,type=int)
    p.add_argument('--split',default=16,type=int)
    p.add_argument('--gmp',type=Path)
    a=p.parse_args()
    build(a.out.resolve(),a.jobs,a.gmp.resolve() if a.gmp else None,a.split)
