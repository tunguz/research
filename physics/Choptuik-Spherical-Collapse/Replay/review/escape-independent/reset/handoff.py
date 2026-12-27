"""Terminal response, four physical resets and both signed atlas covers."""
import argparse
from itertools import pairwise
import json
from templates import Q,HERE,ROOT,TRIAL,R,ctx,check,read,FILES,decimal,proposals
from bounds import rows,response

TRIAL_Q=Q(TRIAL)
SHIFT=Q('5.5e-14')
BASE=41*Q('2e-39')
TANGENT=Q('1.85e-17')
DIM=105
EDGE=Q('3.63e-6')
STEP=Q('.0000151')
PAD=Q('1e-9')
CUT_INPUT=Q('1e-11')
CUT_FIELDS=('constant','normalized','input')
GRAPH_FIELDS=('constant','normalized','forcing','input')


def upward(x,places=60):
    return str(-(-x*10**places//1))+'e-'+str(places)


def column(data,name):
    u,v=data[name]
    check(len(u)==len(v)>0,'column shape')
    check(all(isinstance(x,str) and Q(x)>=0 for x in u+v),'column sign')
    return [[R(x).upper() for x in a] for a in [u,v]],max(Q(x) for x in u+v)


def gains(tag,n=16384):
    stem={0:'predecessor',1:'cut_positive',-1:'cut_negative'}[tag]
    fields=CUT_FIELDS if tag else GRAPH_FIELDS
    raw=read(HERE.parent/'flow'/(stem+'.json'))
    L,M,G,_=proposals(tag)
    y,coeff,metric=rows(n,(L,M),G,tag)
    gain,terminal,path={},{},{}
    peaks=list(map(Q,raw['peaks']))
    check(min(peaks)>=0,'path positivity')
    for k,name in enumerate(fields):
        col,peak=column(raw,name)
        gain[name]=decimal(response(y,coeff,col),60)
        terminal[name]=upward(peak)
        path[name]=upward(max(peaks[2*k:2*k+2]))
    data=dict(gain=gain,terminal=terminal,path=path,guard=raw['guard'],guards=metric)
    if not tag:
        check(Q(raw['d'])==Q('2e-25') and Q(raw['radius'])==EDGE,'forcing offset and radius')
        data['d']=raw['d']
        data['radius']=raw['radius']
        check(cost(data,'path',EDGE,CUT_INPUT)<Q(data['guard']),'full predecessor path')
        check(cost(data,'terminal',EDGE,CUT_INPUT)<PAD,'full predecessor terminal')
    if tag:
        ck=cost(data,'path',1,CUT_INPUT)
        check(ck<PAD and ck<Q(data['guard']),'signed cut domain')
        check(cost(data,'terminal',1,CUT_INPUT)<PAD,'signed terminal domain')
    return data


def cost(data,kind,r,h):
    table=data[kind]
    y=Q(table['constant'])+r*Q(table['normalized'])+h*Q(table['input'])
    if 'forcing' in table:
        y+=(r**2+Q(data['d']))*Q(table['forcing'])
    return y


def estimate(v,graph,columns):
    # The target amplitude starts at the true label divided by mu^4.
    m=TRIAL_Q
    left,right=m-SHIFT,m+SHIFT
    r=v/left**4
    B=BASE
    h=B+DIM*TANGENT*r+Q('.015')*r*r
    wave=list(map(Q,graph['wave']))
    time=list(map(Q,graph['clock']))
    a,b=map(Q,graph['W'])
    J=Q(graph['clock_gain'])
    check(0<len(wave)==len(time)==10 and min(wave+time)>=0,'coefficients')
    record=[]
    for _ in range(4):
        check(0<r<EDGE and h+B<CUT_INPUT,'predecessor domain')
        tail=(r/Q('.00075'))**10/(1-r/Q('.00075'))
        post=sum(w*r**j for j,w in enumerate(wave))+tail*Q(graph['numerator_tail'])
        loss=sum(w*r**j for j,w in enumerate(time))+tail*Q(graph['clock_tail'])
        path=cost(columns,'path',r,h+B)
        tube=cost(columns,'terminal',r,h+B)
        check(path<Q(columns['guard']),'predecessor path')
        check(tube<PAD and loss+tube<Q('1e-7'),'predecessor clock')
        h=Q(upward(cost(columns,'gain',r,h+B)+post+J*loss))
        record.append(list(map(upward,[r,path,tube,loss,h])))
        r=Q(upward(r*m))
    h+=B+max((m/left)**4-1,1-(m/right)**4)*v*(a+(v+r)*b)
    check(h<CUT_INPUT,'family input')
    return Q(upward(h)),record


def launch_points():
    atlas=read(HERE.parent/'trapping/atlas.json')['groups']
    plus=[tuple(map(Q,z['x'])) for z in atlas]
    check(len(plus)==47 and plus[0][1]==22 and plus[-1][0]==Q(7,32) and
          all(l<h<=8*(l//8+1) for l,h in plus) and
          all(a[0]==b[1] for a,b in pairwise(plus)),'positive cover')
    neg=[Q(15,64),Q(5,16),Q(3,8)]+[Q(j*2**i,4) for i in range(6) for j in [2,3]]
    check(len(neg)==15 and neg[-1]==24 and all(l<h for l,h in pairwise(neg)),
          'negative cover')
    check(22/(TRIAL_Q+SHIFT)>plus[-1][0] and 24/(TRIAL_Q+SHIFT)>neg[0],
          'first exit inclusion')
    return dict(positive=plus,negative=list(pairwise(neg)))


def groups(report,columns):
    out,details={},{}
    for name,pts in launch_points().items():
        prices=[]
        steps=[]
        for lo,x in pts:
            h,trace=estimate(x*STEP,report['graph'],columns['graph'])
            q=Q(report[name]['weighted'])+cost(columns[name],'gain',x/24,h)
            if name=='positive':
                q+=Q(report['refit'][lo//8])
            amount=q+41*Q('1e-14')
            prices.append(upward(amount,26))
            steps.append(dict(x=[str(lo),str(x)],predecessors=trace,input=upward(h)))
        out[name]=prices
        details[name]=steps
    return out,details


def premises(report):
    source=read(ROOT/'review/spectral-independent/certificate.json')
    p=source['dominant']
    check(Q(p['trial'])==TRIAL_Q and Q(p['mu_error'])<SHIFT and Q(p['tangent'])<TANGENT,
          'spectral hypotheses')
    profile=read(HERE.parent/'window/profiles.json')
    check(profile['hashes']['trial']==source['evidence']['trial/certificate.json'],'trial source')
    for k,suffix in [('mode','refined_mode'),('base','ray_initial'),('quadratic','quadratic_profile')]:
        check(profile['hashes'][k]==report['inputs']['plan/centre_cone/results/bondi_stage4_'+suffix+'.json'],
              'profile agreement')
    check(profile['hashes']['weight']==report['inputs']['review/escape-independent/weight.json'],
          'weight agreement')
    check(Q(profile['bounds']['embedding'])<DIM and 41*Q(profile['bounds']['base'])<BASE,
          'profile hypotheses')


def run():
    report=read(HERE/'proposal.json')
    premises(report)
    with ctx.workprec(144):
        columns={}
        for name,tag in [('positive',1),('negative',-1),('graph',0)]:
            data=gains(tag)
            check(data['guards']==report[name]['guards'],'nominal domain')
            columns[name]=data
            print(name,data['gain'],flush=True)
    scaled,steps=groups(report,columns)
    budgets=read(HERE/'groups.json')
    used=read(HERE.parent/'flow/launches.json')
    for name,required in scaled.items():
        check(all(Q(x)<=Q(y) for x,y in zip(required,used[name],strict=True)),
              'postcut domain '+name)
        check(all(Q(x)<=Q(y) for x,y in zip(required,budgets[name],strict=True)),
              'increase launch budget for '+name)
    return dict(status='PASS_GIVEN_SMALL_FAMILY_AND_FLOW',
                assumptions=['signed E_(n-5) <= .015','physical section and sign identities',
                             'continuum flow responses and polynomial proposals as regenerated'],
                columns=columns,computed=scaled,steps=steps,inputs=dict(sorted(FILES.items())))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    dest=HERE/'transfer.json'
    raw=json.dumps(run(),indent=2)+'\n'
    if args.write:
        dest.write_text(raw)
    else:
        check(dest.read_text()==raw,'transfer changed')
