"""Propagate each phase subinterval independently from its weighted launch."""
from fractions import Fraction as Q
from pathlib import Path
import multiprocessing as mp
import argparse,time,json,sys
import solve as s
from nodes import HERE,check,digest


def path(tag,g,binno,bins):
    pos=tag=='p'
    if pos:
        clock=json.loads((HERE.parent/'trapping/atlas.json').read_bytes())['groups'][g]
        lo,hi=map(Q,clock['x'])
        end=clock['N']
    else:
        tile=s.boxes[f'm{g}:0']
        lo,hi=tile['lo'],tile['hi']
        end=320 if g<3 else 275 if g<5 else 230
    width=(hi-lo)/bins
    a=lo+binno*width
    for i in range(240 if pos else 120):
        if not pos and g==0:
            yield f'mstart0:{i}',Q(3,16),Q(3,8)
        else:
            yield f'{tag}start{lo//8 if pos else 0}:{i}',lo,hi
    for j in range(end):
        index=f'p{g}.{int(a>=(lo+hi)/2 and f"p{g}.1:{j}" in s.boxes)}:{j}' if pos else f'm{g}:{j}'
        yield index,a,a+width


def trial(task):
    tag,g,b,bs,eps,subs,debug=task
    start=time.monotonic()
    n,o=512,2048
    state=(s.D*(2*o))()
    for i,v in enumerate(s.polygon(o)):state[2*i+1]=s.ceiling(Q(v)*Q(eps))
    peak=[0.]*22
    peak[9]=peak[16]=peak[20]=1e4
    previous=None
    miss=None
    retries=0
    try:
        for idx,(key,a,z) in enumerate(path(tag,g,b,bs)):
            box=s.boxes[key]
            check(box['previous']==previous,'linked faces')
            previous=key
            packet=s.raw(box)
            u=(a-box['lo'])/(z-a)
            v=(box['hi']-box['lo'])/(z-a)
            check(u.denominator==v.denominator==1 and 0<=u<v,'exact tile')
            sub=subs[0] if 'start' in key else subs[1]
            guard=max(1e-10,max(state)*1.8)
            for count in range(8):
                try:
                    ans,terminal,stats=s.run(key,packet,state,n,o,sub,[Q(1)],guard,int(u),int(v))
                    break
                except ArithmeticError as err:
                    retries+=1
                    if err.args[3]==2:
                        guard=max(guard*1.5,err.args[4]*1.5)
                    elif sub<16:sub*=2
                    else:raise
            else:raise ArithmeticError('retries')
            state=ans
            for k in range(22):
                peak[k]=(min if k in [9,16,20] else max)(peak[k],stats[k])
            if stats[17] and miss is None:miss=(key,stats[13:17])
            if idx%40==0 and debug:print(key,b,'e=%.4g'%stats[8],stats[13:16],flush=True)
        last=[max(terminal[k::2]) for k in range(2)]
        ok=(last[0]<=Q(1,2000) and last[1]<=Q(1,2500)) if tag=='p' else (
                stats[18]<Q('.35') and peak[17]==0)
        return dict(tag=tag,group=g,bin=b,bins=bs,launch=eps,sub=subs,
                    seconds=round(time.monotonic()-start,1),retries=retries,
                    status='PASS' if ok else 'MISSED',peak=peak,final=last,edge=stats[18:22],miss=miss)
    except Exception as exc:
        return dict(tag=tag,group=g,bin=b,bins=bs,status='FAILED',at=previous,exc=str(exc),miss=miss)


def command():
    cli=argparse.ArgumentParser()
    cli.add_argument('folder',type=Path)
    cli.add_argument('tests',nargs='+')
    cli.add_argument('--workers',type=int,default=6)
    cli.add_argument('--verbose',action='store_true')
    args=cli.parse_args()
    s.setup(args.folder)
    tests=[]
    for entry in args.tests:
        ident,b,bs,eps,pref,suf=entry.split(',')
        tests.append((ident[0],int(ident[1:]),int(b),int(bs),eps,(int(pref),int(suf)),args.verbose))
    with mp.get_context('fork').Pool(args.workers) as pool:
        for obj in pool.imap_unordered(trial,tests):
            print(json.dumps(obj),flush=True)


if __name__=='__main__':command()
