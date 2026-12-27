"""Bind raw local proposals to the published decompressed inventory.

Only --release needs the full extracted release tmp tree.
"""
import argparse
import gzip
from hashlib import sha256
import json
from multiprocessing import Pool
from pathlib import Path

from defects import SCHEDULE, locations
from run import ROOT, HERE, need

RELEASE="71621ad5f61ddcf171daa90db809ff39c53d819001615c4bd0d25a7bea048960"
NAMES=sorted([k for tag,n in SCHEDULE.items() for j in range(n) for k in locations(tag,j)]+
             [f"stage4-late/{-453000000*i}/cut.json" for i in range(9)])
need(len(NAMES)==len(set(NAMES))==35115,"negative inventory")
ADDITIONAL=["plan/centre_cone/results/bondi_stage4_"+k+".json"
            for k in ["ray_initial","refined_mode","quadratic_profile"]]+[
            "review/escape-independent/weight.json","output/verification/inputs/rt/RefAplusB.dat.xz"]


def hash_file(p):
    x=p.read_bytes()
    return sha256(gzip.decompress(x) if p.suffix==".gz" else x).hexdigest()


def entries(folder,jobs,all_files):
    if all_files:
        names=sorted(p.relative_to(folder).as_posix()
                     for top in ("stage4-clock","stage4-late","stage4-negative","stage4-shape")
                     for p in (folder/top).rglob("*") if p.is_file())
        need(len(names)==95698,"expected 95698 raw proposals and no extras under stage4-*/")
    else:
        names=NAMES
    with Pool(jobs) as pool:
        return dict(zip(names,pool.imap(hash_file,(folder/k for k in names),chunksize=64),strict=True))


def digest(data):
    h=sha256()
    for k,v in sorted(data.items()):
        h.update(f"{v}  tmp/{k}\n".encode())
    return h.hexdigest()


def inventory(data):
    return {"proposals":digest({k:data[k] for k in NAMES}),"count":len(NAMES),
            "definitions":{k:hash_file(ROOT/k) for k in ADDITIONAL}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raw",type=Path,default=ROOT/"tmp")
    p.add_argument("--jobs",type=int,default=8)
    p.add_argument("--release",action="store_true")
    a=p.parse_args()
    data=entries(a.raw,a.jobs,a.release)
    if a.release:
        need(digest(data)==RELEASE,"published root")
    obj=inventory(data)
    need(obj==json.loads((HERE/"inputs.json").read_text()),"pinned input mismatch")
    print("PASS",len(data),"payloads,",obj["count"],"negative inputs",obj["proposals"])


if __name__=="__main__":
    main()
