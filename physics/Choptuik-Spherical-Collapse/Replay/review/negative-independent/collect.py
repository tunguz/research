"""Exact second scan of the native witnesses and finite join checks."""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path

from face import terminal
from joins import join, edge_pads, ceiling
from run import Q, ROOT, HERE, decode, A, PD, need, SIZES, up

RULES=((0,470,0,202),(470,490,124,178),(490,500,150,169),
       (500,510,165,162),(510,520,180,155))
S=10**12
COLUMNS={"zero":1,"first":1,"small":2,"pred":2,"cut":3,"base":3}


def digest(path):
    h=sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    return h.hexdigest()


def tree(folder,files):
    h=sha256()
    for name in sorted(files):
        h.update(f"{digest(folder/name)}  {name}\n".encode())
    return h.hexdigest()


def rnd(x,lower=False):
    a,b=x.as_integer_ratio()
    return (a*S)//b if lower else -((-a*S)//b)


def hits(edge):
    a,b,c,d,e,f=edge
    need(0<=a<=b<520*S//1000 and c<=d and e<=f,"edge domain")
    need(max(-c,d)<=340*S//1000,"global q cap")
    low,high=max(0,c,-d),max(-e,f)
    out=[]
    for j,(l,r,m,n) in enumerate(RULES):
        if b>=l*(S//1000) and a<=r*(S//1000):
            need(low>=m*(S//1000) and high<=n*(S//1000),("joint test",j,edge))
            out.append((j,low,high))
    need(out,"edge cover")
    return out


class Scan:
    def __init__(self):
        self.count=0
        self.kmin=self.L=S
        self.kmax=self.q=self.w=self.G=self.U=self.J=self.N=self.it=self.fill=0
        self.row=[[0,S,0] for _ in RULES]

    def put(self,r,late):
        need(all(map(math.isfinite,r)) and 0<=r[1]<r[0]<.01 and
             r[2].is_integer() and 1<=r[2]<=100,"inclusion")
        if not late:
            need(r[1]<up(Q("1e-9")) and r[0]>=up(Q("1e-9")),"small tube")
        need(min(r[9:])>=0 and 0<r[15]<=r[16],"range signs")
        need(all(r[j]<=r[j+1] for j in (3,5,7)),"inverted edge")
        edge=[rnd(r[j],j%2==1) for j in range(3,9)]
        for i,lo,hi in hits(edge):
            n,q,w=self.row[i]
            self.row[i]=[n+1,min(lo,q),max(hi,w)]
        self.kmin=min(self.kmin,edge[0])
        self.kmax=max(self.kmax,edge[1])
        self.q=max(self.q,-edge[2],edge[3])
        self.w=max(self.w,-edge[4],edge[5])
        self.L=min(self.L,rnd(r[9],True))
        for key,j in (("G",10),("N",11),("U",12),("J",13)):
            setattr(self,key,max(getattr(self,key),rnd(r[j])))
        self.it=max(self.it,int(r[2]))
        x,y=r[1].as_integer_ratio()
        u,v=r[0].as_integer_ratio()
        self.fill=max(self.fill,-((-S*x*v)//(y*u)))
        self.count+=1

    def report(self,late):
        need(self.G<7*S and self.fill<S and self.L>(5 if late else 21)*(S//100)
             and self.N<(36 if late else 13)*S and self.U<(83 if late else 30)*S,"regularity")
        if not late:need(self.J<170*S,"early metric")
        return dict(steps=self.count,k=[self.kmin,self.kmax],abs_q=self.q,abs_Q=self.w,
                    L_min=self.L,G=self.G,N=self.N,U=self.U,J=self.J,
                    max_guard_fraction=self.fill,max_iterations=self.it,
                    joint=[[n,q,w] if n else [0,None,None] for n,q,w in self.row])


def columns(path,n,count):
    values=decode(path,2)
    need(len(values)==(n+1)*count,"terminal columns")
    out=[]
    for i in range(count):
        j=i*(n+1)
        p=values[j]
        need(all(0<=x<=y and math.isfinite(y) for pair in values[j+1:j+1+n]
                 for x,y in zip(pair,p,strict=True)),"terminal peak")
        out.append(max(p))
    return out


def physical_rules(early,results):
    # Count each simultaneous enclosure once, including the shared prefixes.
    need(early["status"]=="PASS_CONDITIONAL_EARLY_EDGE" and early["half_period_cells"]==4096
         and early["matched_additions_k_q_Q"]==["1.1e-6","8.5e-8","1.7e-7"]
         and 0<=early["k"][0]<=early["k"][1]<520000000 and early["abs_q"]<=340000000,
         "optical coverage")
    out=[]
    for i,(rule,old) in enumerate(zip(RULES,early["strips"],strict=True)):
        need(list(rule)==old["rule_per_1000"],"optical knots")
        rows=[results[k]["joint"][i] for k in ("pred","cut","prefix","suffix")]
        if old["cells"]:
            rows.append((old["cells"],1000*old["abs_q_min"],1000*old["abs_Q_max"]))
        hits0=sum(n for n,_,_ in rows)
        lo=min(q for n,q,_ in rows if n)
        hi=max(w for n,_,w in rows if n)
        need(hits0>0 and lo>=rule[2]*(S//1000) and hi<=rule[3]*(S//1000),"closed row")
        out.append([hits0,lo,hi])
    return out


def report(work,raw):
    sweeps=work/"sweeps"
    need((sweeps/"complete").read_bytes()==b"132 comparisons\n","unfinished")
    early=json.loads((work/"early.json").read_bytes())
    joins=json.loads((work/"moving.json").read_bytes())
    prices=join(joins)
    files=[]
    grids=set()
    scans={}
    peaks={}
    paths={}
    def read(name,steps,phase=None):
        late=phase is not None
        n=512 if late else 1024
        nc=COLUMNS.get(name,1)
        width=25 if name in ("zero","first") else 17
        rows=decode(sweeps/(name+".trace"),width)
        need(len(rows)==steps,"incomplete trace")
        key="central" if name in ("zero","first","small") else name
        file=key+".bin"
        need((work/"ranges"/file).stat().st_size==steps*n*14*8,"range count")
        grids.add(file)
        files.extend(name+"."+ext for ext in ("trace","plan","end"))
        scan=scans.setdefault(phase or name,Scan())
        for r in rows:scan.put(r,late)
        p=columns(sweeps/(name+".end"),n,nc)
        if not late:peaks[name]=p
        if name=="base":
            need(all(r[0]==up(Q("1.1e-9")) for r in rows),"base guard")
        if phase=="prefix":
            need((sweeps/(name+".state")).stat().st_size==(2048+1)*16,"prefix state")
            files.append(name+".state")
        return rows[-1]
    for key in COLUMNS:read(key,129*16)
    for group,slabs in enumerate(SIZES):
        read(f"p{group}",120*2,"prefix")
        for tile in range(8):
            name=f"g{group}b{tile}"
            row=read(name,slabs*4,"suffix")
            low,high,core,scaled=terminal(raw,group,tile,row)
            need(Q(".01055762")<low<=high<Q(".048639") and
                 core<Q(".108708") and scaled<Q(".79316"),"terminal weak cut")
            paths[name]=[rnd(low,True),rnd(high),rnd(core),rnd(scaled)]
    need(len(grids)==130 and len(files)==410 and len(paths)==112,"schedule")
    results={key:scan.report(key in ("prefix","suffix")) for key,scan in scans.items()}
    need(all(r[0]>0 for r in results["suffix"]["joint"]),"unvisited row")
    c,g,f=map(Q,peaks["base"])
    need(c<Q("1e-17") and g<Q("34.75") and f<198,"base responses")
    pads=edge_pads(g)
    need(all(pads[k]<S*Q(cap) for k,cap in
             zip(("k","q","Q"),early["matched_additions_k_q_Q"],strict=True)),"early match")
    peaks["small"][0]=Q(peaks["small"][0])/A**2
    peaks["pred"][0]=Q(peaks["pred"][0])/PD
    need(peaks["small"][0]<Q("5e-8") and peaks["small"][1]<38,"corrected response")
    schedules=sum(v.count for v in scans.values())
    need(schedules==130304 and sum(SIZES)==3580,"total count")
    def worst(j):
        fn=min if j==0 else max
        name=fn(paths,key=lambda k:paths[k][j])
        return [name,paths[name][j]]
    return {
        "status":"PASS_CONDITIONAL_NEGATIVE_SWEEPS",
        "scope":"Given the RT ball, section data and early induction. See README.md.",
        "input":json.loads((HERE/"inputs.json").read_bytes()),
        "rebuild_sha256":{
            **{x:digest(work/x) for x in ("negative.ndjson","defects.json","early.json","moving.json")},
            "range_files":tree(work/"ranges",grids),"sweep_files":tree(sweeps,files)},
        "nodes":35106,"products":245742,"steps":schedules,
        "late_steps_shared":scans["prefix"].count+scans["suffix"].count,
        "late_steps_expanded":8*scans["prefix"].count+scans["suffix"].count,
        "joint_rules_per_1000":RULES,
        "physical_joint":physical_rules(early,results),
        "units":"1e-12 for bounds except where labeled. Joint rows are [hits, floor |q|, cap |Q|].",
        "optical_cells":early["half_period_cells"],"early_match":pads,
        "peaks_e45_per_unit":{key:[ceiling(v,10**45) for v in seq] for key,seq in peaks.items()},
        "launches":prices,"max_launch_fraction":max(row["fraction_e12"] for row in prices),
        "scans":results,
        "terminal_order":["R_min","R_max","abs_Q","scaled_abs_derivative"],
        "extremes":[worst(j) for j in range(4)],"paths":paths
    }


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("work",type=Path)
    ap.add_argument("--raw",type=Path,default=ROOT/"tmp")
    args=ap.parse_args()
    print(json.dumps(report(args.work,args.raw),indent=2))
