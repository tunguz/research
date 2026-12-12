"""Optional second pass for exact supports with no first-pass arbitrary-rank proof."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
import gzip
import json
from exceptional import HERE,moments
from sweep import save
from strengthen import strengthen


def resolve(task):
    name,m=task
    cert=moments.discover(m,depth=5,rounds=5,strengthen=True)
    if cert:
        moments.verify(m,cert)
        return [name,"higher",cert]
    return strengthen(task)


if __name__=="__main__":
    D=json.loads(gzip.decompress((HERE/"runs/hunt.json.gz").read_bytes()))["runs"]
    jobs=[([k,j],r["mask"]) for k,d in enumerate(D) for j,r in enumerate(d["records"])
          if r["decision"] in ("reduced","pending")]
    with ProcessPoolExecutor(14) as pool:
        answers=list(pool.map(resolve,jobs))
    save(HERE/"runs/completion.json.gz",answers)
    print(Counter(x[1] for x in answers))
    print([x[0] for x in answers if x[1]=="unresolved"])
