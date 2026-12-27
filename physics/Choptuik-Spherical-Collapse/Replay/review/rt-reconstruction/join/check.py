"""From every fresh Stage 1 finite and exterior record to the inverse bounds.

No legacy implementation, inverse ledger or residual ledger is read.
The last implication has an explicit residual hypothesis.
"""
import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
import json
import lzma
from pathlib import Path

from gaps import COARSE, REFINED, MU, TABLES, need, tables
from high import CONFIG, FIELD, exterior
from transport import THETA, U, estimates, k1, k2

ROOT = Path(__file__).resolve().parents[1]
HEADER = 'i,field,m,n,part,p,mass,H,den,product,compression,matrix'.split(',')
RADIUS = Q(1,1<<277)
RESIDUAL = Q(15312135,1<<320)
ROWS = tuple(Q(t)/(1<<320) for t in ('1644339.33','2789640.17','5843455.64','5034699.10'))


def upward(x, places=18):
    need(isinstance(x,(int,Q)) and x>=0,'unsigned rational display')
    q = 10**places
    a,b = divmod(-((-x*q)//1),q)
    return f'{a}.{b:0{places}d}'


def coordinates(name):
    M,N,H,_ = CONFIG[name]
    for f,h in enumerate(H,1):
        for m in range(int(f==4),M,2):
            for n in range(int(f==1), N, 2 if f==1 else 1):
                for part in range(2 if m else 1):
                    yield f,m,n,part,h


def columns(name,rows):
    need(next(rows)==HEADER,'low column format')
    for j,(row,key) in enumerate(zip(rows,coordinates(name),strict=True)):
        i,f,m,n,part,p,mass,h,den,ex,cut,box = map(int,row)
        need(i==j and (f,m,n,part,h)==key,'low column key',j)
        need(12<=p<=42 and 0<mass<1<<31,'dyadic bounds',j)
        need(den==h*(1<<(p+50)) and min(ex,cut,box)>=0,'charges',j)
        d = Q(ex+cut+box,den)
        need(d<1,'column defect',j)
        yield f'low:{i}',f,Q(mass,1<<p),d


def inverse(name,folder,high):
    _,_,H,sectors = CONFIG[name]
    with lzma.open(folder/(name+'.csv.xz'),'rt',encoding='ascii',newline='') as f:
        low = list(columns(name,csv.reader(f)))
    need(len(low)==(34887 if name=='primary' else 2925),'low count')
    high_rows = [('high:'+s,FIELD[s],Q(1),Q(high[s]['defect'])) for s in sectors]
    return aggregate(low,high_rows,H)


def aggregate(low,high,H):
    data = low+high
    first,id0 = max((d,label) for label,_,_,d in low)
    second,id1 = max((d,label) for label,_,_,d in high)
    need(all(0<=d<1 and m>0 for _,_,m,d in data),'invalid paired input')
    Y,peak = max((m/H[f-1]/(1-d),label) for label,f,m,d in data)
    V = max(m for _,_,m,_ in data)
    # Given Y, return to the first affine estimate for each column.
    byfield = []
    for f,h in enumerate(H,1):
        bound,key = max((m+h*d*Y,label) for label,j,m,d in data if j==f)
        need(bound<=h*Y,'paired estimate')
        byfield.append((bound,key))
    costs = [x for x,label in byfield]
    L = max(costs)
    summary = dict(low_columns=len(low),low_max=upward(first),low_at=id0,
        high_max=upward(second),high_at=id1,
        V_norm=str(V),weighted_inverse=str(Y),paired_at=peak,
        one_pass=upward(Y*max(H)),two_pass=upward(L),
        components=[dict(field=f,upper=upward(x),exact=str(x),at=label)
                    for f,(x,label) in enumerate(byfield,1)])
    return summary,costs,V,max(first,second)


def contraction(costs,j,b,z):
    """Two alternative hypotheses, total residual or the four separate rows."""
    J,L = max(j),max(costs)
    C = k2(Q(1))+J*k1(Q(1))
    linear = L*max(C*z,C*b+6*J*z)
    quadratic = L*max(C,6*J)
    lipschitz = linear + quadratic*RADIUS
    slope = linear + quadratic*RADIUS/2
    need(lipschitz<1 and MU>b+RADIUS,'contraction domain')
    need(len(j)==len(costs)==len(ROWS)==4 and sum(ROWS)<RESIDUAL,'residual split')
    gains = [a*t for a,t in zip(j,costs,strict=True)]
    def apply(y):
        a = y/RADIUS
        need(a+slope<1,'self-map')
        rho = a/(1-slope)
        need(0<rho<1,'solution radius')
        bits = 277
        while rho*(1<<(bits+1-277))<1:
            bits += 1
        return dict(a0=upward(a),self_map=upward(a+slope),
                    fraction_of_radius=upward(rho), strict_power=-bits)
    total = apply(max(gains)*RESIDUAL)
    rows = apply(sum(t*g for t,g in zip(ROWS,gains,strict=True)))
    need(total['strict_power']<=-284,'joint correction')
    return dict(C=upward(C),linear=upward(linear),quadratic=upward(quadratic),
                lipschitz=upward(lipschitz),total_residual=total,row_residuals=rows)


def corrected(V,eta,omega,b,z):
    J = 1/MU
    def perturb(s):
        return V*s**-102*((b+RADIUS)*(k2(s)+J*k1(s)/2)+3*J*(z+RADIUS))
    direct = eta+perturb(Q(1))
    far = 1+V*U**-102*(1+J*(MU*k1(U)/2+3*omega))
    alpha = (1-THETA)/(1-U)
    chord = (1-alpha)*eta+alpha*far
    reduced = chord+perturb(THETA)
    need(0<alpha<1 and max(direct,reduced)<1,'sharp injectivity')
    return dict(full_weight=upward(direct),at_lower_scale=upward(far),
                chord=upward(chord),reduced_weight=upward(reduced))


def operator_bounds(root,table_dir):
    hi = exterior(root/'exterior',(table_dir/'RefA.dat').read_bytes())
    return {name:inverse(name,root/'finite',hi[name]) for name in CONFIG},hi


def report(root,table_dir,operators_only=False):
    files = ('finite/primary.csv.xz','finite/sharp.csv.xz',
             'exterior/boxes.txt','exterior/certificate.json')
    def hashes():
        return {f:sha256((root/f).read_bytes()).hexdigest() for f in files}
    records = hashes()
    op,hi = operator_bounds(root,table_dir)
    j,details = estimates()
    data = dict(status='PASS_GIVEN_FRESH_COLUMN_AND_BOX_ENCLOSURES',
                records=records,coarse_sha256=COARSE,exterior=hi,
                transport=details,inverse={k:v[0] for k,v in op.items()})
    if not operators_only:
        omega,b,z = tables(table_dir)
        data['gap'] = dict(refined_sha256=REFINED,omega_A=str(omega),
                           parameter=str(b),fields=str(z))
        data['conditional'] = dict(
            hypotheses=dict(total_residual=str(RESIDUAL),row_residuals=list(map(str,ROWS))),
            ball=contraction(op['primary'][1],j,b,z),
            sharp_on_joint_ball=corrected(*op['sharp'][2:],omega,b,z))
    need(hashes()==records,'evidence changed during join')
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path,default=ROOT)
    parser.add_argument('--tables',type=Path,default=TABLES)
    parser.add_argument('--operators-only',action='store_true')
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    d = report(args.root,args.tables,args.operators_only)
    payload = json.dumps(d,indent=2,sort_keys=True)+'\n'
    if args.out:
        args.out.write_text(payload)
        print(d['status'])
        for name,v in d['inverse'].items():
            print(name,v['low_max'],v['high_max'],v['one_pass'],v['two_pass'])
        if 'conditional' in d:
            print(json.dumps(d['conditional'],indent=2))
    else:
        print(payload,end='')


if __name__=='__main__':
    main()
