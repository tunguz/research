"""Exact enumeration and complete-measurement loss replay for the Bob orientation."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip, json, os, subprocess, sys
from low import HERE, PRE, direct
from enlarge import ordinary, special
from keys import need, mask

sys.path.insert(0,str(HERE.parents[1]/"round44"))
import loss

EXPECTED={
    "12222":(7448,68234122,45366157,846145211,1056029916,709787),
    "12223":(98753,526855529,259008246,892530168,1334200052,667486),
    "12233":(625060,2085352069,531015559,782680803,1397597244,409741),
    "12333":(2127496,5368493651,303773217,334439747,959723658,152862),
    "22222":(11048,161454278,70035276,491683152,794858101,526976),
    "22223":(181979,986949598,212302399,450041191,762829600,222119),
    "22233":(1581658,4005092981,162322471,189774889,315143113,55247),
}


def build(path,tmp):
    exe=tmp/path.stem
    subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",path,"-o",exe],check=True)
    return exe


def invoke(cmd,rows=()):
    p=subprocess.run(cmd,input="".join(t+"\n" for t in rows),text=True,capture_output=True,check=True)
    return p.stdout.splitlines(),p.stderr.split()


def projections(tmp,n,quick):
    cached=gzip.decompress((HERE/"graphs.txt.gz").read_bytes()).decode().splitlines()
    need(len(cached)==81487,"graph archive")
    if quick:
        print("Using archived marked graphs, first pass skipped",flush=True)
        return cached
    exe=build(HERE/"hub.cpp",tmp)
    def job(pair):
        profile,i=pair
        lines,s=invoke([exe,str(i),str(n),profile])
        need(s[0]==profile and int(s[-1])==len(lines),"shard")
        return tuple(map(int,s[1:])),{t.split(" :")[0] for t in lines}
    graphs=set()
    with ThreadPoolExecutor(n) as pool:
        jobs=pool.map(job,[(p,i) for p in EXPECTED for i in range(n)])
        for p in EXPECTED:
            counts=[]
            for i in range(n):
                stat,g=next(jobs)
                counts.append(stat)
                graphs.update(g)
            sums=tuple(map(sum,zip(*counts)))
            need(sums==(n*EXPECTED[p][0],)+EXPECTED[p][1:],"profile "+p)
            print("PASS",p,"graphs, free nodes, first covers, additions, late nodes, leaves",EXPECTED[p],flush=True)
    need(len(graphs)==535428,"distinct projections")
    records,_=invoke([build(HERE/"reduce.cpp",tmp)],sorted(graphs))
    need(records==cached,"canonical projections")
    print("PASS",len(graphs),"projections,",len(records),"marked graphs",flush=True)
    return records


def few(tmp,n,quick):
    exe=build(PRE/"whole.cpp",tmp)
    def job(i):
        return invoke([exe,str(i),str(n),str(minimum)])[0]
    with ThreadPoolExecutor(n) as pool:
        minimum=2
        two=sum(pool.map(job,range(n)),[])
        need(len(two)==1463,"two cycles")
        templates=(PRE/"one.txt").read_text().splitlines()
        need(len(templates)==140,"one cycle")
        if not quick:
            minimum=3
            first=sum(pool.map(job,range(n)),[])
            need(len(first)==576 and sorted({" ".join(t.split()[:3]) for t in first})==templates,"Round 47 full projection search")
        else:
            print("Using Round 47 one-cycle projections",flush=True)
    one,_=invoke([exe,"lift"],templates)
    need(len(one)==576,"one cycle lift")
    records=[direct(t) for t in one+two]
    print("PASS small selected degree",len(records),flush=True)
    return records


def records(tmp,n,quick):
    high=projections(tmp,n,quick)
    exe=build(HERE/"lift.cpp",tmp)
    def replay(i):
        l,c=invoke([exe],high[i::n])
        return l,tuple(map(int,c))
    with ThreadPoolExecutor(n) as pool:
        batches=list(pool.map(replay,range(n)))
    records=[s for l,c in batches for s in l]
    counts=tuple(map(sum,zip(*(c for l,c in batches))))
    need(len(records)==counts[2]==281910 and counts[0]==81487,"whole covers")
    print("PASS full Bob search, graphs, nodes, leaves, larger groups",counts,flush=True)
    extra=build(HERE/"extras.cpp",tmp)
    source=tmp/"signatures"
    def test(graphs,covers):
        source.write_text("".join(t+"\n" for t in graphs))
        l,_=invoke([extra,source],covers)
        need(len(l)==len(covers),"extras length")
        return l
    out=test(high,records)
    low=few(tmp,n,quick)
    return out+test(low,low)


def games(lines,n):
    with ProcessPoolExecutor(n) as pool:
        direct_keys=set()
        residual=[]
        for keys,r in pool.map(ordinary,(lines[i:i+6000] for i in range(0,len(lines),6000))):
            direct_keys.update(keys)
            residual.extend(r)
        need((len(direct_keys),len(residual))==(18976,1646),"first enlargement")
        print("PASS",len(direct_keys),"keys,",len(residual),"further searches",flush=True)
        more=set()
        counts=Counter()
        for keys,c in pool.map(special,(residual[i:i+32] for i in range(0,len(residual),32))):
            more.update(keys)
            counts.update(c)
    need(counts=={"nodes":51787,"games":18063} and len(more)==693 and len(more-direct_keys)==335,"joint enlargement")
    print("PASS",dict(counts),len(more),"keys,",len(more-direct_keys),"new",flush=True)
    return direct_keys|more


def check(row):
    key,typ,val,proof=row
    m=mask(key)
    method={"joint":loss.verify,"conditional":loss.verify_conditional}[typ]
    x=method(m["alice"],m["bob"],loss.forbidden(m),proof)
    need(x==Fraction(val) and x>0,"loss")
    return x


def verify(keys,n):
    with gzip.open(HERE/"loss.jsonl.gz","rt") as f:
        data=[json.loads(t) for t in f]
    have={(tuple(a),tuple(map(tuple,g))) for (a,g),*r in data}
    need(have==keys and len(data)==len(keys)==19311,"exact key list")
    with ProcessPoolExecutor(n) as pool:
        low=min(pool.map(check,data,chunksize=40))
    print("PASS",len(keys),"Bob certificates",dict(Counter(row[1] for row in data)),"minimum",low,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--quick",action="store_true")
    p.add_argument("--workers",type=int,default=min(os.cpu_count() or 1,12))
    p.add_argument("--export",type=Path)
    args=p.parse_args()
    n=args.workers
    need(n>0,"worker count")
    with TemporaryDirectory() as folder:
        lines=records(Path(folder),n,args.quick)
    keys=games(lines,n)
    if args.export:args.export.write_text(json.dumps(sorted(keys)))
    verify(keys,n)

