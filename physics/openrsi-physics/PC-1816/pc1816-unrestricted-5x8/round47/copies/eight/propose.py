"""Optional discovery only. The replay takes the stored integer certificates."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys
import gzip
import json
from cases import support
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/"round44"))
import loss


def propose(k):
    import dual, conditional
    m = support(k)
    a,b,z = m["alice"],m["bob"],loss.forbidden(m)
    for kind,solver,check in [("joint",dual.propose,loss.verify),
                              ("conditional",conditional.propose,loss.verify_conditional)]:
        record = solver(a,b,z)
        if record:
            check(a,b,z,record)
            return kind,record
    return "failed",k


if __name__=="__main__":
    todo = json.load(open(sys.argv[1]))
    with ProcessPoolExecutor(6) as pool:
        data = list(pool.map(propose,todo))
    from collections import Counter
    print(Counter(a for a,b in data))
    raw = json.dumps(data,separators=(",",":")).encode()
    Path(__file__).with_name(sys.argv[2]).write_bytes(gzip.compress(raw,mtime=0))
