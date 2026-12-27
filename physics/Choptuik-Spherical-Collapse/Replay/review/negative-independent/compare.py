"""Optional comparison with published arrays, strictly downstream of the rebuild."""
import json
from argparse import ArgumentParser
from pathlib import Path
from run import HERE, Q, A, PD, decode, need
from joins import ceiling

PAIRS=(("base","base",("constant","input","unit")),("pred","predecessor",("forcing","input")),
       ("cut","cut_negative",("constant","normalized","input")),("small","small",("forcing","input")))


def compare(work):
    ratios={}
    count=0
    for kind,out,keys in PAIRS:
        ref=json.loads((HERE.parent/"escape-independent/flow"/(out+".json")).read_bytes())
        vals=decode(work/"sweeps"/(kind+".end"),2)
        need(len(vals)==len(keys)*1025,"comparison length")
        for c,key in enumerate(keys):
            mul=PD if key=="forcing" and kind=="pred" else A*A if key=="forcing" else 1
            v=vals[c*1025:(c+1)*1025]
            ratio=max(Q(x)/(Q(y)*mul) for u,t in zip(v[1:],zip(*ref[key],strict=True),strict=True)
                      for x,y in zip(u,t,strict=True))
            need(0<=ratio<1,"terminal response larger than reference")
            ratios[kind+"."+key]=ceiling(ratio)
            count+=2048
    need(count==20480,"response count")
    return dict(checked=count,max_ratios_e12=ratios)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("work",type=Path)
    print(json.dumps(compare(p.parse_args().work),indent=2))
