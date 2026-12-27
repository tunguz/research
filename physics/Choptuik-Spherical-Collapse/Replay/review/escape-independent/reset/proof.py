"""Direct power-series proof for both moving physical reset maps."""
import argparse,json
from fractions import Fraction as Q
from math import prod
from templates import (HERE,ROOT,RAW,H,NODE,FILES,ctx,R,read,check,decimal,bounds,
                       clock_solve,cheb_norm,substitute,radial_data,proposals,cardinal,ball)
import composition
from bounds import angles, rows, norms, response


def correction():
    """Prove the weighted discrepancy between global and three local fits."""
    raw=[read(RAW/'stage4-late'/str(k*NODE)/'cut.json')[1] for k in range(25)]
    check(all(len(r)==193 for r in raw),'template dimensions')
    result=[]
    for t in range(3):
        nodes=[Q((8*t+i),12)-1 for i in range(9)]
        diffs=[]
        for i,x in enumerate(nodes):
            gweights=[prod((x-Q(j,4)+1)/(Q(k-j,4)) for j in range(9) if k!=j)
                      for k in range(9)]
            check(sum(gweights)==1,'partition')
            diffs.append([sum(r[j]*a for r,a in zip(raw[::3],gweights,strict=True))-v
                          for j,v in enumerate(raw[t*8+i])])
        # Difference in each third's own normalized coordinate.
        stencil=cardinal([Q(i,4)-1 for i in range(9)])
        # Use the power norm of the difference, avoiding a separate Lebesgue estimate.
        cost=sum(abs(sum(w*r for w,r in zip(col,line,strict=True)))
                 for col in zip(*stencil,strict=True) for line in zip(*diffs,strict=True))
        # Alternative direct interpolation bound. Every cardinal modulus is
        # bounded by endpoint modulus in each of its eight linear factors.
        cap=Q(0)
        for i in range(1024):
            upper=Q(0)
            for k in range(9):
                upper+=prod(Q(max(abs(i-128*j),abs(i+1-128*j)),abs(128*(k-j)))
                            for j in range(9) if j!=k)
            cap=max(upper,cap)
        check(cap<12,'cardinal sum')
        small=cap*max(sum(map(abs,row)) for row in diffs)
        top=41*min(cost,small)/(1<<104)
        check(top<Q('2.20e-22'),'refit')
        result.append(decimal(ball(top)))
    return result


def solve(tag,nr=16384):
    n=10 if not tag else 14
    ctx.cap=n
    with ctx.workprec(352):
        T=R(read(ROOT/'review/retention-independent/axis.json')['T'][0])
        T=T.union(R(read(ROOT/'review/retention-independent/axis.json')['T'][1]))
        L,M,G,clock=proposals(tag)
        if not tag:
            clock=clock_solve(L,T)
        l=substitute(L,clock,n)
        m=substitute(M,clock,n)
        X,E,er=radial_data(l,clock,T)
        degree,bits=(480,248) if not tag else (340,188)
        numer,fees=composition.numerator(l,m,G,X,E,degree,bits)
        d=R('.00075')*H if not tag else R(64)
        cap,time_cap,b=composition.disk(L,M,clock,G,T,d)
        radius=R('3.63e-6')*H if not tag else R(1)
        times=clock[0]+R(0,sum(abs(t)*radius**j for j,t in enumerate(clock) if j).upper())
    with ctx.workprec(144):
        y,terms,metrics=rows(nr,(L,M),G,tag)
        a,h=map(R,metrics['window'])
        margin=R('1e-7') if not tag else R('9e-6')
        check(a+margin<times<h-margin,'proposal interval')
        floor=R(metrics['L_min'])
        speed=R(metrics['speed'])
        unit=response(y,terms)
        fmax=max((f/w).upper() for w,la,g,c,left,right,f,x in terms)
        fees=[(z).upper() for z in fees]
        summary=dict(order=n,radial=nr,degree=degree,bits=bits,disk=decimal(d),
                     numerator_cap=decimal(cap),clock_cap=decimal(time_cap),
                     disk_variation=decimal(b),clock_interval=bounds(times),
                     unit=decimal(unit),clock_gain=decimal(fmax),guards=metrics)
        if tag:
            # Whole interval theta in [-1,1], independently of interpolation.
            tail=d**(-n)/(1-1/d)
            tm=sum(abs(v) for v in er)+time_cap*tail
            numerator=sum(cheb_norm(v)+z for v,z in zip(numer,fees,strict=True))+cap*tail
            wave=numerator/(floor*floor)
            move=(tm+R('1e-9'))/speed
            check(wave<R('1e-19') and tm<R('1.5e-20') and
                  move<R('3.03e-10')<margin,'true crossing')
            summary.update(wave=decimal(wave),clock=decimal(tm),movement=decimal(move),
                           weighted=decimal(41*wave+fmax*tm))
        else:
            U=[1/((la/R(0,R('1e-9')).exp()).abs_lower()**2*w)
               for w,la,*_ in terms]
            prices=[]
            for j,row in enumerate(numer):
                top=max(((v.abs_upper()+fees[j])*cost).upper()
                        for v,cost in zip(angles(row,nr),U,strict=True))
                prices.append(decimal(top*H**j,66))
            summary.update(W=[decimal(v) for v in norms(y)],wave=prices,
                           clock=[decimal(abs(v)*H**j,66) for j,v in enumerate(er)],
                           numerator_tail=decimal(cap*41/floor**2),clock_tail=decimal(time_cap))
    return summary


def run(nr):
    result={}
    for name,tag in [('graph',0),('positive',1),('negative',-1)]:
        result[name]=solve(tag,nr)
        print(name,result[name],flush=True)
    result['refit']=correction()
    read(HERE.parent/'weight.json')
    result['inputs']=dict(sorted(FILES.items()))
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    cli.add_argument('--radial',type=int,default=16384)
    opt=cli.parse_args()
    certificate=run(opt.radial)
    path=HERE/'proposal.json'
    data=json.dumps(certificate,indent=2)+'\n'
    if opt.write:
        path.write_text(data)
    else:
        check(data==path.read_text(),'proposal report changed')
