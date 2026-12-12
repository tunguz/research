"""Prove a clique-number sandwich at one fixed marginal; save checkable witnesses."""
import argparse
import gzip
import json
import sys
from pathlib import Path
import subprocess
from itertools import combinations
from tempfile import TemporaryDirectory
from supports import write_geometry
from pair_certificates import Oracle, orbit, verify_dual, verify_primal, required

HERE=Path(__file__).resolve().parent
POINTS=HERE.parent/'points'


def adjacency(path):
    raw=path.read_bytes()
    required(len(raw)==729*92, "graph must contain 729 labelled vertices")
    return [int.from_bytes(raw[i:i+92],'little') for i in range(0,len(raw),92)]


def dump_graph(path,adj):
    path.write_bytes(b''.join(a.to_bytes(92,'little') for a in adj))


def read_geometry(path):
    with path.open() as f:
        m=int(f.readline())
        state,*table=[tuple(map(int,l.split())) for l in f]
    return m,state,table


def run_point(row, full, proposal_path, clique, positive, maximum, destination, saved=None):
    cyclic=not full
    use_supplement=cyclic and row["index"] in (547,659)
    if use_supplement:
        sys.path.insert(0, str(HERE.parent/"geometry"/"secondary"))
        from secondary_geometry import row_for
        from secondary_proof import apply_supplement
        recorded=row_for(row["index"])
        required(row["unitary"]==recorded["unitary"] and row["diagonal_weights"]==recorded["diagonal_weights"],
                 "supplement requires the recorded unitary and diagonal marginal")
    out={'point':row['index'],'label':row['label'],'marginal':'regenerated_full' if full else 'diagonal',
         'clique':clique,'dual':[],'primal':[],'viability':[]}
    with TemporaryDirectory() as d:
        d=Path(d);geometry=d/'geometry';up=d/'upper'
        write_geometry(row,geometry,full)
        initial=json.loads(subprocess.check_output([positive,geometry,proposal_path,up,'full' if full else 'diagonal']))
        m,state,table=read_geometry(geometry)
        oracle=Oracle(table,state,m) if saved is None else None
        proposal=adjacency(proposal_path);upper=adjacency(up)
        cache={key:{(a,b):p for a,b,p in saved[key]} if saved else {} for key in ('dual','primal','viability')}
        def witness(key,a,b):
            a,b=orbit(a,b,cyclic)[0]
            if (a,b) in cache[key]:
                proof=cache[key][a,b]
            elif saved is None:
                proof=oracle.solve(a,b,'negative' if key=='dual' else 'positive')
                cache[key][a,b]=proof
            else:return False
            if proof is None:return False
            if key=='dual':verify_dual(table,state,m,a,b,proof)
            else:verify_primal(table,state,m,a,b,proof)
            return True

        required(len(set(clique))==len(clique) and all(0<=v<729 for v in clique),"bad proposed clique")
        edges={orbit(a,b,cyclic)[0] for a,b in combinations(clique,2)}
        for a,b in sorted(edges):
            required(witness('dual',a,b), f"uncertified clique edge at {row['index']}, {a},{b}")
        missing=[v for v in initial['unverified_words'] if not witness('viability',v,v)]
        def remove(a,b):
            for x,y in orbit(a,b,cyclic):
                upper[x]&=~(1<<y);upper[y]&=~(1<<x)

        if saved:
            for a,b,_ in saved['primal']:
                required(witness('primal',a,b),"bad stored compatible pair");remove(a,b)
        if use_supplement:
            apply_supplement(row["index"],upper)
        while True:
            dump_graph(up,upper)
            bound=json.loads(subprocess.check_output([maximum,up,str(len(clique)+1)]))
            top=bound['clique']
            required(len(top)>=len(clique),"upper graph lost a certified lower edge")
            if len(top)==len(clique):break
            if saved:
                top=json.loads(subprocess.check_output([maximum,up]))["clique"];break
            targets={orbit(a,b,cyclic)[0] for a,b in combinations(top,2) if not (proposal[a]>>b&1)}
            changed=False
            for a,b in sorted(targets):
                if (a,b) not in cache['primal'] and witness('primal',a,b):
                    remove(a,b);changed=True
            if not changed:
                top=json.loads(subprocess.check_output([maximum,up]))["clique"];break
        for key in cache:
            out[key]=[[a,b,val] for (a,b),val in sorted(cache[key].items()) if val is not None]
        out.update(lower=len(clique),upper=len(top),viable_words=729-len(missing),unverified_words=sorted(missing))
        if saved:
            required(out['upper']<=saved['upper'] and out['lower']==saved['lower']
                     and out['viable_words']>=saved['viable_words'],"claimed bound not reproduced")
        else:
            destination.parent.mkdir(parents=True,exist_ok=True)
            destination.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
    return {k:out[k] for k in ('point','marginal','lower','upper','viable_words')}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index',type=int);parser.add_argument('proposal',type=Path)
    parser.add_argument('clique',type=Path);parser.add_argument('certificate',type=Path)
    parser.add_argument('--positive',type=Path,required=True);parser.add_argument('--maximum',type=Path,required=True)
    parser.add_argument('--full',action='store_true');parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    row=next(r for r in json.loads((POINTS/'inputs.json').read_text()) if r['index']==args.index)
    saved=json.loads(gzip.decompress(args.certificate.read_bytes())) if args.verify else None
    clique=saved['clique'] if saved else json.loads(args.clique.read_text())['clique']
    print(json.dumps(run_point(row,args.full,args.proposal,clique,args.positive,args.maximum,args.certificate,saved)),flush=True)

if __name__=='__main__':main()
