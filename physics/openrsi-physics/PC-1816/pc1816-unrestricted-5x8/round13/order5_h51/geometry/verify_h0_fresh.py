#!/usr/bin/env python3
"""Replay direct compatibility decisions needed by the H0 fresh-state clique proof."""
import argparse
import gzip
from itertools import combinations
import json
from pathlib import Path
from fresh_trace import required_pairs
from f3_geometry import eligible
from f3_rank import check_prime
from verify_f3 import FRESH_TARGET, dual, primal, require, support_column

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate",type=Path,default=Path(__file__).with_name("h0_fresh.json.gz"))
    doc=json.loads(gzip.decompress(parser.parse_args().certificate.read_bytes()))
    check_prime()
    # Strict diagonal dominance, with a rational upper bound on each off-diagonal magnitude.
    for i in range(3):
        bound=sum(abs(FRESH_TARGET[3+2*n])+abs(FRESH_TARGET[4+2*n])
                  for n,pair in enumerate(combinations(range(3),2)) if i in pair)
        require(FRESH_TARGET[i]>bound,"non-positive-definite target")
    adj=[int(row,16) for row in doc["guide"]]
    clique=doc["clique"]
    require(len(adj)==729 and len(set(clique))==len(clique)==34 and all(0<=v<729 for v in clique),"graph dimensions")
    positive,nodes=required_pairs(adj,len(clique))
    positive.update((w,w) for w in range(729))
    negative={tuple(sorted(p)) for p in combinations(clique,2)}
    require(positive.isdisjoint(negative),"overlapping proof requests")
    counts=[0,0]
    for a,b,kind,cert in doc["records"]:
        lines,planes=eligible(a,b,"H0")
        if kind in ("p","b") and (a,b) in positive:
            for v in cert:support_column(v,lines,planes,"H0")
            ids=tuple(tuple(v) if type(v) is list else v for v in cert)
            require(len(set(ids))==len(ids),"duplicate primal column")
            primal(ids,"H0",FRESH_TARGET)
            positive.remove((a,b));counts[0]+=1
        elif kind=="d" and (a,b) in negative:
            dual(cert,lines,planes,"H0",FRESH_TARGET)
            negative.remove((a,b));counts[1]+=1
        else:raise ValueError(f"unvalidated proof request {(a,b,kind)}")
    require(not negative and not positive,"missing proof requests")
    print(json.dumps({"point":"H0, fresh full marginal","words":729,"positive_including_diagonals":counts[0],
                      "incompatible_clique_pairs":counts[1],"clique":clique,"maximum_clique":len(clique),
                      "upper_search_nodes":nodes},indent=2))

if __name__=="__main__":
    main()
