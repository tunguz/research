"""Post-run comparison to earlier decimal thresholds. No solver uses that file."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse
import json


def compare(folder,prior):
    def load(name):
        return json.loads((folder/name).read_text())

    raw=prior.read_bytes()
    old=json.loads(raw)
    red=load('reduction.json')
    circle=load('circle.json')
    gains=load('gains.json')
    count=load('count/certificate.json')
    f,i=old['forward'],old['inner']
    margins={}
    def check(label,new,limit,lower=False):
        gap=F(limit)-F(new)
        if lower:
            gap=-gap
        if gap<=0:
            raise ArithmeticError((label,gap))
        margins[label]=str(gap)

    if not (old['anchor_sha256']==red['anchor'] and F(i['weight'])==F(9,200)
            and F(f['weight'])==F(143,200) and
            (count['winding']['inside'],count['winding']['outside'])==(i['inside'],i['outside'])):
        raise ValueError('conventions')
    for k in ('inner','forward'):
        check(k+'_weight_factor',gains['q_'+k][1],old[k]['q'])
    for j in range(3):
        check(f'observation_{j}',gains['observation'][j],f['observation'][j])
        for k in range(2):
            check(f'causal_{j}_{k}',gains['causal'][j][k],f['causal'][j][k])
            check(f'twisted_{j}_{k}',gains['twisted'][j][k],i['gains'][j][k])
    for j in range(2):
        check(f'endpoint_{j}',gains['endpoint'][j][0],f['initial'][j])
        for k in range(2):
            check(f'control_{j}_{k}',gains['endpoint'][j][k+1],f['controls'][j][k])
    if len(margins)!=23:
        raise ValueError('finite quantities')
    for k in ('inner','forward'):
        check(k+'_F_radius',red[k]['F_radius'],old[k]['F_radius'])
    for j,c in enumerate(circle['channels']):
        check(f'interpolation_{j}',c['inflated_gain'],i['gains'][j//2][j%2])
    check('deflated',circle['deflated'],i['det_square_floor'],True)
    check('schur',count['model']['schur']['min_gap'],i['schur_gap_floor'],True)
    check('perturbation',count['model']['perturbation'],i['det_change'])
    return dict(target_sha256=sha256(raw).hexdigest(),finite_quantities=23,
                additional_checks=len(margins)-23,strict_margins=margins)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('folder','prior','out'):
        p.add_argument('--'+key,type=Path,required=True)
    args=p.parse_args()
    result=compare(args.folder,args.prior)
    args.out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print('All',len(result['strict_margins']),'strict comparisons passed')
