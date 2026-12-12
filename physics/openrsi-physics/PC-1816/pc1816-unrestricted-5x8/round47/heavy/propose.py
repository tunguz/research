"""Optional discovery using Round 44 solvers. All successful proposals are replayed."""

from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json, sys, gzip
from collections import Counter
from keys import mask

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss


def run(key):
    import conditional, dual

    m = mask(key)
    a, b, z = m["alice"], m["bob"], loss.forbidden(m)
    for typ, prop, replay in [
        ("joint", dual.propose, loss.verify),
        ("conditional", conditional.propose, loss.verify_conditional),
    ]:
        p = prop(a, b, z)
        if p:
            return [key, typ, str(replay(a, b, z, p)), p]
    return [key, "pending"]


if __name__ == "__main__":
    archive = Path(sys.argv[1])
    jobs = json.loads(Path(sys.argv[2]).read_text())
    parts = Counter()
    with ProcessPoolExecutor(int(sys.argv[3])) as pool, archive.open("w") as out:
        for i, row in enumerate(pool.map(run, jobs, chunksize=8)):
            print(json.dumps(row, separators=(",", ":")), file=out, flush=True)
            parts[row[1]] += 1
            if (i + 1) % 500 == 0:
                print(i + 1, parts, flush=True)
    print("done", parts, flush=True)
