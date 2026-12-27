"""Bernstein range jobs. One prefix per group, one suffix per closed bin."""
from atlas import HERE,RAW,check,F,groups,patches,dump,digest
import argparse,subprocess
from pathlib import Path


def subdivisions(i,n,prefix):
    if prefix:
        return 2 if i<190 else 4
    return 4 if n-i>16 else 8 if n-i>4 else 16 if n-i>1 else 32


def plan(atlas,n=512):
    steps={}
    lines=[]
    def save(key,p,d,s,i):
        check(int(p)==p and int(d)==d and 0<=p<d<=384,'Bernstein domain')
        seq=steps.setdefault(key,[0])
        check(len(seq)==i+1,'slab index '+key)
        pos=seq[-1]
        seq.append(pos+s)
        return f'{key} {int(p)} {int(d)} {pos}'
    for (g,i,part),chart in patches(atlas):
        jobs=[]
        if g<0:
            fit=-1-g
            s=subdivisions(i,240,True)
            for a in atlas:
                if a['fit']!=fit:continue
                lo,hi=map(F,a['x'])
                p,d=(lo-8*fit)/(hi-lo),8/(hi-lo)
                jobs.append(save('p'+str(a['g']),p,d,s,i))
        else:
            a=atlas[g]
            s=subdivisions(i,a['n'],False)
            d=a['bins']//(1+int(i>=a['split']))
            for j in range(d):
                jobs.append(save(f'g{g}b{j+part*d}',j,d,s,i))
        lines.append(f'{n} {s} {len(jobs)} '+' '.join(x for x,v in chart)+' '+' '.join(jobs))
    check(len(lines)==6727 and len(steps)==335,'range counts')
    return steps,lines


def run(w,root,jobs,n):
    w.mkdir(parents=True,exist_ok=False)
    steps,lines=plan(groups(root),n)
    (w/'plan').write_text('\n'.join(lines)+'\n')
    dump(w/'steps.json',dict(cells=n,offsets=steps))
    subprocess.run(['clang++','-std=c++20','-O3','-ffp-contract=off',HERE/'fields.cpp',
                    '-lz','-o',w/'fields'],check=True)
    subprocess.run([w/'fields',root,w,w/'plan',str(jobs)],check=True)
    for k,v in steps.items():
        check((w/(k+'.bin')).stat().st_size==v[-1]*n*14*8,k)
    print('PASS',sum(v[-1] for v in steps.values()),'space-time strips')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--raw',type=Path,default=RAW)
    p.add_argument('--jobs',type=int,default=10)
    p.add_argument('--cells',type=int,default=512)
    a=p.parse_args()
    run(a.out.resolve(),a.raw.resolve(),a.jobs,a.cells)
