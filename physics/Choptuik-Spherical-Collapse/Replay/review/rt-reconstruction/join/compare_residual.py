"""Optional post-run consistency check on external polynomial residual evidence."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

from gaps import COARSE, REFINED, need


def compare(fresh,external):
    a,b = json.loads(fresh),json.loads(external)
    need(a['coarse_sha256']==b['hashes']['RefA.dat']==COARSE and
         a['gap']['refined_sha256']==b['hashes']['RefAplusB.dat']==REFINED,'raw data')
    costs = a['conditional']['hypotheses']
    gaps = dict(omega_A='coarse',parameter='scalar_difference',fields='field_difference')
    for k,ref in gaps.items():
        gap = Q(b['norms'][ref])-Q(a['gap'][k])
        need(0<=gap<Q(1,1<<400) and (Q(b['norms'][ref])*2**400).denominator==1,
             'outward rounding',k)
    slack = [(Q(v)-Q(w))*2**320 for v,w in zip(costs['row_residuals'],b['rows'],strict=True)]
    total = (Q(costs['total_residual'])-Q(b['norms']['residual']))*2**320
    need(len(slack)==4 and min(slack)>0 and total>0,'polynomial caps')
    return dict(result='CONSISTENT_WITH_EXTERNAL_RESIDUAL_BOUNDS',
                join_sha256=sha256(fresh).hexdigest(),
                external_residual_sha256=sha256(external).hexdigest(),
                gap_comparisons=list(gaps),total_slack_in_2pow_minus_320=str(total),
                row_slacks_in_2pow_minus_320=list(map(str,slack)))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('external',type=Path)
    p.add_argument('--join',type=Path,default=Path(__file__).with_name('certificate.json'))
    args=p.parse_args()
    print(json.dumps(compare(args.join.read_bytes(),args.external.read_bytes()),sort_keys=True,indent=2))
