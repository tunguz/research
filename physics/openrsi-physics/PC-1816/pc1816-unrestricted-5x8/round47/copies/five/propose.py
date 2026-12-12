"""Optional discovery with the Round 44 dependencies. Never used by replay."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import gzip
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import jobs, loss


def propose(m):
    import dual, conditional
    a,b,z = m["alice"],m["bob"],loss.forbidden(m)
    for kind,solver,check in [("joint",dual.propose,loss.verify),
                              ("conditional",conditional.propose,loss.verify_conditional)]:
        record = solver(a,b,z)
        if record:
            check(a,b,z,record)
            return kind,record
    raise RuntimeError("no loss certificate")


if __name__=="__main__":
    todo = list(jobs())
    with ProcessPoolExecutor(5) as pool:
        data = list(pool.map(propose,todo))
    raw = json.dumps(data,separators=(",",":")).encode()
    Path(__file__).with_name("loss.json.gz").write_bytes(gzip.compress(raw,mtime=0))
