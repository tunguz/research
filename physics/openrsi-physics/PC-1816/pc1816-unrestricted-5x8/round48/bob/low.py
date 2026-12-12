"""Recover the small-degree selections from Round 47's component search."""
from pathlib import Path
import sys
from itertools import product
from operator import or_
from functools import reduce
HERE=Path(__file__).resolve().parent
PRE=HERE.parents[1]/"round47"/"copies"/"eight"
sys.path.insert(0,str(PRE))
from cases import parse, bits, must, wt


def direct(line):
    A,x,B=parse(line)
    A=sorted(A,key=lambda a:sum(not v&x for v in a))
    profile="".join(str(sum(not v&x for v in a)) for a in A)
    # Place x above the ordinary columns to leave room for fresh incidences.
    a=sum(A,[])
    u=1<<max(v.bit_length() for v in a)
    def move(v):
        return v^x^u if v&x else v
    graph=" ".join(map(str,["direct",profile,u]+list(map(move,a))))
    free=[reduce(or_,w) for w in product(*A) if not reduce(or_,w)&x]
    for i,b in enumerate(B):
        if not free:break
        must(not b&x,"premature shared column")
        free=[v for v in free if b&~v]
        phase=i+1
    must(not free,"missing free word")
    return graph+" : "+" ".join(map(str,[phase]+list(map(move,B))))

