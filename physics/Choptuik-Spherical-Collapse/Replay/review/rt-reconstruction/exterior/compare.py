"""Retest the earlier exterior inequalities on their precise boxes, after a fresh build."""
import argparse
import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import build as B


ARCHIVE = B.ROOT/'review/rt-independent/exterior/leaves.json'
DIGEST = '16b404b912077deaf8535b1b0c60c5eab9e04e819b3b8cee7e2869b123761638'


def compare(archive,fresh,tails):
    B.check(len(archive)==len(fresh)==8569,'box count')
    B.check(B.cover(archive)==B.cover(fresh),'parity count')
    margin=[]
    for old,new in zip(archive,fresh,strict=True):
        B.check(old[:5]==new[:5],'record mismatch')
        slack=(old[-1]<<6)-new[-1]
        # Stronger check: even the omitted division shifts fit in this slack.
        B.check(F(slack,B.U)>tails[old[0]][1],'published bound insufficient',old,new)
        margin.append(slack)
    answer={}
    for i,key in enumerate(B.NAMES):
        indexes=[j for j,r in enumerate(archive) if r[0]==i]
        k=min(indexes,key=margin.__getitem__)
        answer[key]=dict(boxes=len(indexes),minimum_slack=margin[k],witness=archive[k][1:5],
                         old_units36=archive[k][-1],new_units42=fresh[k][-1],
                         omitted=str(tails[i][1]))
    return answer


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--workers',type=int,default=4)
    ap.add_argument('--output',type=Path,default=B.WORK)
    ap.add_argument('--sanitize',action='store_true')
    args=ap.parse_args()
    stream,tails=B.pack()
    buf=ARCHIVE.read_bytes()
    B.check(sha256(buf).hexdigest()==DIGEST,'archived claims hash')
    old=json.loads(buf)
    B.check(set(old)=={'primary','sharp'} and len(old['primary'])==7 and len(old['sharp'])==3,
            'archive systems')
    archive=[[s,*entry] for s,rows in enumerate(old['primary']+old['sharp']) for entry in rows]
    B.cover(archive)
    # Supply geometry only. The evaluator has no access to any published price.
    fresh=B.native(stream,[x[:5] for x in archive],args.workers,False,args.sanitize)
    answer=compare(archive,fresh,tails)
    B.check(sum(answer[k]['boxes'] for k in 'abcdefg')==6086,'primary published count')
    text=''.join(' '.join(map(str,row))+'\n' for row in fresh)
    result=dict(status='PASS_ALL_PUBLISHED_BOXES',claims_sha256=DIGEST,
                forcing_sha256=sha256(stream.encode()).hexdigest(),sectors=answer,
                rechecked_sha256=sha256(text.encode()).hexdigest(),
                source_sha256={p.name:sha256(p.read_bytes()).hexdigest()
                               for p in [B.HERE/k for k in ('build.py','enclose.cpp','compare.py')]},
                units=B.U,minimum_slack=min(a['minimum_slack'] for a in answer.values()),
                boxes=len(archive),including_omitted_shifts=True)
    args.output.mkdir(exist_ok=True,parents=True)
    (args.output/'rechecked.txt').write_text(text)
    (args.output/'comparison.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(result['status'],result['boxes'],result['minimum_slack'])


if __name__=='__main__':
    main()
