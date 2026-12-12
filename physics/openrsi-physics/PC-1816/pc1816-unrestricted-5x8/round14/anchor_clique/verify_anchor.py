#!/usr/bin/env python3
"""Exclude a seven-setting cover for every shared state on a rational CKM box."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "obstructions"))
from verify import WORDS, coefficients, corners_at, error, positive_compression, require, trace_bounds

CENTER = (F(2,7), F(3,10), F(1,3), F(1,16))


def main():
    proof = json.loads(gzip.decompress((HERE/"certificate.json.gz").read_bytes()))
    radius = F(proof["radius"])
    require(tuple(map(F,proof["center"]))==CENTER and proof["sign"]==1 and radius==F(1,400),"wrong anchor geometry")
    bounds = tuple((x-radius,x+radius) for x in CENTER)
    expected_region = [{"sign":1,"bounds":[[str(a),str(b)] for a,b in bounds],"method":"new_centre_clique"}]
    require(expected_region==json.loads((HERE/"regions.json").read_text()),"region differs from proof")
    width = sum((a-b)**2 for a,b in bounds)/8
    corners = [corners_at(t,1) for t in product(*bounds)]

    def positive_plane(form_data, allowance, p):
        return all(positive_compression(form_data, planes[p], allowance) for planes,_ in corners)

    cuts = []
    for word,h in proof["cuts"]:
        require(len(word)==6 and all(type(x) is int and x in (0,1,2) for x in word),"invalid cut word")
        require(len(h)==9 and all(type(x) is int for x in h),"invalid Hermitian cut")
        data, bound = coefficients(h), error(h,width,True)
        require(all(positive_plane(data,bound,3*i+x) for i,x in enumerate(word)),"single-word compression failed")
        cuts.append(h)
    clique = proof["words"]
    require(len(set(clique))==len(clique)==8 and all(type(x) is int and 0<=x<729 for x in clique),"wrong clique")
    require(len(proof["mixtures"])==28,"missing pair witnesses")
    for (a,b),terms in zip(combinations(clique,2),proof["mixtures"]):
        require(terms and all(type(i) is int and 0<=i<len(cuts) and type(n) is int and n>0 for i,n in terms),
                "invalid dual mixture")
        h = [-sum(n*cuts[i][j] for i,n in terms) for j in range(9)]
        packed = coefficients(h)
        plane_error, line_error = error(h,width,True), error(h,width,False)
        s,t = [{3*i+x for i,x in enumerate(WORDS[v])} for v in (a,b)]
        for p in s&t:
            require(positive_plane(packed,plane_error,p),"common-plane compression failed")
        for i,j in product(s-t,t-s):
            key = tuple(sorted((i,j)))
            require(all(trace_bounds(packed,lines[key])[0]>line_error for _,lines in corners) or
                    positive_plane(packed,plane_error,i) or positive_plane(packed,plane_error,j),
                    "mixed-line positivity failed")
    print(f"Verified all 28 pairs of clique {clique} at every shared state on the closed {radius} box.")


if __name__=="__main__":
    main()
