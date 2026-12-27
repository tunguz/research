"""Reconstruct both moving sections. Requires python-flint."""
import argparse
import json
from pathlib import Path
from flint import ctx
import nominal
import pred_clock
import section_clock
import target_weights
from section import section
from joins import join


def reconstruct(raw, work):
    result={"weights": target_weights.verify()}
    for stage in ("pred","cut"):
        ctx.prec=160
        item=section(raw,work/"sweeps",stage,16384)
        item["clock"]=pred_clock.verify(raw,"fresh") if stage=="pred" else section_clock.verify(raw)
        item["nominal"]=nominal.certify(raw,stage,clock=item["clock"])
        result[stage]=item
    join(result)
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("raw",type=Path)
    ap.add_argument("work",type=Path)
    a=ap.parse_args()
    print(json.dumps(reconstruct(a.raw,a.work),indent=2))
