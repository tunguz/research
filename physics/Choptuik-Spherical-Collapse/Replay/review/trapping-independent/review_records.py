"""Independent rational checks on saved summaries, not a substitute for the PDE runs.

Only this optional check uses the displayed scalar table of the mass supplement
for its last corollary. No upstream verifier, C++ program or raw data needed.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent


def require(test,why):
    if not test:
        raise ValueError(why)


def check_row(r,legacy=False):
    # Check physical products directly with integer powers. Do not use
    # the root finder, helpers, or decimal extrema from the solver.
    if legacy:
        g,j,d,n,k=r['domain']
        labels,core,strips,bins,nt=r['mesh']
        require(nt*k==r['steps']*n and r['steps']==r['values'][0],'prescribed cut')
    else:
        g,j,d=(r[x] for x in ('g','j','d'))
        labels,core,strips,bins,nt=r['grid']
    key=g,j,d
    require(max(labels,core,strips,bins,nt)<=65536 and min(labels,core,strips,bins,nt)>0
            and nt%strips==0 and labels%128==0,key)
    count,total,failed,*fields=r['values']
    require(failed>=0 and 0<count<=nt and total==count*(bins+1) and
            Q(57*count,1000*nt)<=Q(13737,256000),key)
    (ulo,uhi,alpha,slack,cl,ch,tl,th,sm,hm,qm,gs,gj,gv,gq,prev,
     s,S,jlo,J,v,V,q,A)=[Q(float.fromhex(x)) for x in fields]
    require(ulo<=uhi and cl<=ch and tl<=th and 0<alpha<Q('.106075') and slack>Q(1,2**19),key)
    require(sm>Q('.002121') and hm>Q('.04633') and 0<=qm<Q('7.187'),key)
    require(min(gs,gj,gv,gq)>0 and sm<=s<=S and v<=V and -qm<=q<=A<=qm,key)
    require(jlo<=J<-Q(1,10**6) and (legacy or J<-Q(1,65536)<=prev),key)
    e,scale,rad,coef=map(Q,r['bounds'])
    require(e>0 and scale>Q('.01107995') and rad>Q('.004') and coef>Q('.030'),key)
    x=Q(r['phase_upper'])
    require(Q(7,32)<=x<=22 and s*scale**2>=rad**2,key)
    base=(1-Q('1.12e-15'))/(Q('100.154')*Q('.0000151')*x)
    require(base>1 and (s*scale**2)**115*base**86>=(2*coef)**230,key)
    require((s*scale**2)**50*base**37>(2*Q('.02510'))**100,key)
    return key


def load(name):
    summary=json.loads((HERE/(name+'.json')).read_bytes())
    data=gzip.decompress((HERE/(name+'-leaves.jsonl.gz')).read_bytes())
    require(sha256(data).hexdigest()==summary['stream_sha256'],'stream hash')
    for file,digest in summary['sources'].items():
        require(sha256((HERE/file).read_bytes()).hexdigest()==digest,file)
    return summary,[json.loads(x) for x in data.splitlines()]


def check(name):
    summary,rows=load(name)
    legacy=name=='comparison'
    require(len(rows)==summary['leaves']==(994 if legacy else 992),'leaf count')
    require(sum(row['values'][1] for row in rows)==summary['accepted_boxes'],'box count')
    require(sum(row['values'][0] for row in rows)==summary['time_steps'],'time count')
    if legacy:
        require(len(summary['min_inclusion_margins'])==13 and
                all(Q(pair[0])>=0 for pair in summary['min_inclusion_margins'].values()),
                'comparison margins')
    # Independent description of the phase groups in descending order.
    widths=[2]*6+[1]*2+[Q(1,2)]*10+[Q(1,4)]*4+[Q(1,8)]*8+[Q(1,16)]*8+[Q(1,32)]*9
    ends=[Q(0)]*len(widths)
    for row in rows:
        g,j,d=check_row(row,legacy)
        require(0<=g<47 and d>0 and ends[g]==Q(j,d)<1,'phase cover')
        ends[g]=Q(j+1,d)
        require(Q(row['phase_upper'])==22-sum(widths[:g+1])+widths[g]*ends[g],
                'physical phase')
    require(all(z==1 for z in ends) and 22-sum(widths)==Q(7,32),'phase endpoints')
    print(name,len(rows),'closed leaves,',summary['accepted_boxes'],'boxes, products passed')


def exterior_join():
    # Optional corollary only. Three premises below are the last row of
    # the Stage 4 mass supplement, with the coefficient rounded up.
    y,b,old=map(Q,('.009134556062110','.001408916300719','533813.399'))
    t=Q('.921955')
    require(t*t>Q(34,40) and 0<t<1,'square root')
    new=y-b*(1-t)
    def loss(Y,n):
        return -sum((-2*Y)**j/factorial(j) for j in range(1,n+1))
    require(0<new<y and loss(y,4)>0 and old*loss(new,3)<Q('527445.473')*loss(y,4),
            'exterior comparison')
    print('Given the exterior estimates in the mass supplement, final coefficient < 527446.')


if __name__=='__main__':
    check('certificate')
    check('comparison')
    exterior_join()
