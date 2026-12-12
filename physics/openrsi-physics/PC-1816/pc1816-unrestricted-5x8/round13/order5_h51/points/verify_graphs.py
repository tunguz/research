#!/usr/bin/env python3
"""Replay maximum cliques of the frozen float-conic graphs; geometry is checked separately."""
import argparse
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
N = 729
W = (N+7)//8
GRAPH_BYTES = N*W

def graph_rows():
    records = json.loads((HERE/"graph_maxima.json").read_text())
    archive = gzip.decompress((HERE/"adjacency.bin.gz").read_bytes())
    if len(archive)!=len(records)*GRAPH_BYTES:
        raise ValueError("adjacency archive length mismatch")
    for k, record in enumerate(records):
        data=archive[k*GRAPH_BYTES:(k+1)*GRAPH_BYTES]
        if sha256(data).hexdigest()!=record["sha256"]:
            raise ValueError("adjacency digest mismatch")
        yield record,data

def load_graph(index,marginal):
    """Return the stored proposal and 729 bit rows; coordinates are lexicographic base three."""
    for rec,data in graph_rows():
        if (rec["index"],rec["marginal"])==(index,marginal):
            return rec,[int.from_bytes(data[i:i+W],"little") for i in range(0,len(data),W)]
    raise KeyError((index,marginal))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--index",type=int,help="restrict replay to one scan index")
    ap.add_argument("--solver",type=Path,help="use an already built copy of maximum_clique.cpp")
    args=ap.parse_args()
    inputs={r["index"]:r for r in json.loads((HERE/"inputs.json").read_text())}
    screen=json.loads((HERE.parents[2]/"round11/order5_m6/results/phaseA_order5_scan_r11.json").read_text())["summary_by_fam"]["H_5_1"]
    by_name={r["label"]:r for r in inputs.values()}
    if len(inputs)!=111 or any(sum(r["status"]==key for r in inputs.values())!=screen["counts"][key] for key in ("live_I","live_W_only")):
        raise ValueError("scan counts disagree with round eleven")
    for old in screen["lowest_15_viable"]:
        row=by_name[old["label"]]
        if row["status"]!=old["status"] or row["category"]!=old["cat"]:raise ValueError("scan identity mismatch")
        if row["status"]=="live_W_only":
            h=[[complex(float.fromhex(re),float.fromhex(im)) for re,im in line] for line in row["recomputed_marginal_hex"]]
            dev=sum(abs(h[i][j] - ((1/3) if i==j else 0))**2 for i in range(3) for j in range(3))**0.5
            if [round(h[j][j].real,5) for j in range(3)]!=old["G_diag"] or round(dev,6)!=old["dI"]:
                raise ValueError("regenerated state differs from the archived precision")
    expected={(r["index"],m) for r in inputs.values()
              for m in (["I/3"] if r["status"]=="live_I" else ["fresh","diagonal"])}
    if args.index is not None: expected={k for k in expected if k[0]==args.index}
    done=set()
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        executable=args.solver.resolve() if args.solver else tmp/"maximum_clique"
        if args.solver is None:
            subprocess.run(["c++","-std=c++17","-O3",str(HERE/"maximum_clique.cpp"),"-o",str(executable)],check=True)
        path=tmp/"graph.bin"
        for row,data in graph_rows():
            key=row["index"],row["marginal"]
            if args.index is not None and args.index!=key[0]:continue
            if key in done or key not in expected or row["label"]!=inputs[key[0]]["label"]:
                raise ValueError(f"unexpected graph record {key}")
            done.add(key)
            adj=[int.from_bytes(data[i:i+W],"little") for i in range(0,len(data),W)]
            if sum(bin(x).count("1") for x in adj)!=2*row["edges"]:
                raise ValueError(f"edge count mismatch {key}")
            cl=row["clique"]
            if (len(set(cl))!=len(cl) or len(cl)!=row["omega"] or any(not 0<=v<N for v in cl)
                    or any(not (adj[i]>>j&1) for i,j in combinations(cl,2))):
                raise ValueError(f"invalid clique {key}")
            path.write_bytes(data)
            result=json.loads(subprocess.check_output([str(executable),str(path)]))
            if result["omega"]!=len(cl):raise ValueError(f"upper bound mismatch {key}")
    if not done or done!=expected:raise ValueError("incomplete graph coverage")
    print(f"Verified {len(done)} stored graph maxima on {len({i for i,m in done})} parameter rows.")

if __name__=="__main__":
    main()
