"""Build / run a deterministic parallel replay of the sparse enumeration."""
from concurrent.futures import ThreadPoolExecutor
import subprocess
from pathlib import Path
from collections import Counter
import argparse


def run(binary,kind,workers):
    rows=subprocess.check_output([binary,kind,"generate"]).splitlines(True)
    def chunk(i):
        sub=subprocess.run([binary,kind,"search"],input=b"".join(rows[i::workers]),
                           check=True,capture_output=True)
        return tuple(map(int,sub.stderr.split())),sub.stdout.splitlines()
    with ThreadPoolExecutor(workers) as pool:
        records=list(pool.map(chunk,range(workers)))
    stats=tuple(map(sum,zip(*(s for s,_ in records))))
    lines=sorted(row for _,c in records for row in c)
    if stats[2]!=len(lines) or stats[0]!=len(rows):
        raise ValueError("incomplete search")
    return stats,lines


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("kind",choices=["fork","long","six"])
    ap.add_argument("out")
    ap.add_argument("--workers",type=int,default=8)
    args=ap.parse_args()
    stats,lines=run(args.binary,args.kind,args.workers)
    print(args.kind,stats,flush=True)
    Path(args.out).write_bytes(b"\n".join(lines)+b"\n")
