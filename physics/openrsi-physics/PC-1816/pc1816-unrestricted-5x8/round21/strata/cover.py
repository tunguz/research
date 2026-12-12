"""Replay the remaining five generic scalar covers and the orthogonal endpoint."""
import json
from math import isqrt
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify as strata


def main():
    support = strata.r20
    # Use one chart specialization common to every setting of a profile.
    prime = 998244353
    if any(prime%d==0 for d in range(2,isqrt(prime)+1)):
        raise ValueError("composite modulus")
    support.PRIME = prime
    support.IMAG = pow(3,(prime-1)//4,prime)
    support.SEEDS = (45791,)
    if (support.IMAG**2+1)%prime:
        raise ValueError("wrong reduction of i")
    raw = support.CENSUS.read_bytes()
    strata.check(strata.sha256(raw).hexdigest()==support.CENSUS_HASH,"census digest")
    bases = {e["ha_idx"]:e["tris"] for e in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    archive = json.loads((strata.HERE/"certificates.json").read_text())
    joint = strata.HERE.parent/"joint"/"common_marginal.cpp"
    counts = {"cover":0,"endpoint":0}
    with TemporaryDirectory() as tmp:
        binary = os.path.join(tmp,"scalar-cover")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",str(joint),"-o",binary],check=True)
        for kind in (2,3):
            for item in archive[str(kind)]:
                if item["mode"]!="dimension":
                    continue
                triple = tuple(item["triple"])
                relation,keys = strata.closure(bases[kind],triple)
                if kind==3 and relation==(0,1):
                    # These are the repeated rays on disjoint pairs. The
                    # companion-angle verifier excludes p=0 for all realizations.
                    strata.check(set(bases[kind][0]) & set(bases[kind][1]) == {0}
                                 and set(bases[kind][2]) & set(bases[kind][3]) == {1},
                                 "wrong endpoint anchors")
                    counts["endpoint"] += 1
                    continue
                data = strata.encode(kind,bases[kind],triple,keys,"original",None,None)
                header, body = data.split("\n",1)
                light = {2:54,3:12}[kind]
                data = header.rsplit(" ",1)[0]+f" {light}\n"+body
                print(f"Type {kind}, perpendicular pair {relation}",flush=True)
                subprocess.run([binary,"--scalar-cover"],input=data,text=True,check=True)
                counts["cover"] += 1
    strata.check(counts=={"cover":5,"endpoint":1},"scalar follow-up census")
    subprocess.run([sys.executable,"-B",str(strata.HERE.parent/"disjoint"/"verify.py")],check=True)
    print("Five additional generic scalar profiles and the orthogonal type-3 endpoint passed.")


if __name__=="__main__":
    main()
