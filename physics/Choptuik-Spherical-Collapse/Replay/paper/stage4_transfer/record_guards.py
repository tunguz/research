"""Replay the pinned flow code, recording every accepted or rejected late chart.

This is instrumentation of the reviewed implementation. It is NOT a second
implementation of its C++ range or sweep arithmetic. Run with Python 3.10+.
"""
import argparse
import gzip
from hashlib import sha256
import json
import math
import multiprocessing
from pathlib import Path
import sys
import tempfile
from check_bounds import ROOT, PIN, MANIFEST, check


FLOW = ROOT/'review/escape-independent/flow'
HEADER = 'branch,group,bin,chart,part,parts,subdivisions,return_code,guard,max_error\n'


def task(row):
    # Keep the released retry policy. Observe the actual arguments returned
    # through the Python/C++ boundary, including each failed attempt.
    import late
    import solve
    log = []
    original = solve.run
    tag, group, tile = (row[k] for k in ('tag','group','bin'))

    def observed(key, packet, state, n, o, sub, weights, guard, part, parts):
        before = bytes(state)
        base = f'{tag},{group},{tile},{key},{part},{parts},{sub},'
        try:
            output = original(key, packet, state, n, o, sub, weights, guard, part, parts)
        except ArithmeticError as err:
            check(bytes(state) == before and err.args[3] in (1,2), 'failed trial changed input')
            log.append(base+f'{err.args[3]},{guard.hex()},{err.args[4].hex()}\n')
            raise
        error = output[2][8]
        check(bytes(state) == before, 'aliased input')
        check(0 <= error < guard and math.isfinite(guard), 'strict guard '+key)
        log.append(base+f'0,{guard.hex()},{error.hex()}\n')
        return output

    solve.run = observed
    try:
        actual = late.trial((tag, group, tile, row['bins'], row['launch'], tuple(row['sub']), False))
    finally:
        solve.run = original
    actual.pop('seconds',None)
    # The driver returns tuples for sub and miss. The published format
    # uses JSON arrays for both, so compare their JSON serializations.
    check(json.dumps(actual, allow_nan=False) == json.dumps(row, allow_nan=False),
          f'replay discrepancy {tag} {group} {tile} {actual}')
    return ''.join(log).encode()


def run(folder, target, workers):
    raw = (ROOT/MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == PIN, 'manifest')
    hashes = {k:v for v,k in (r.split(maxsplit=1) for r in raw.decode().splitlines())}
    for key in ('nodes.py','launch.py','late.py','solve.py','everywhere.py','range.cpp',
                'sweep.cpp','paths.json','receipt.json','../trapping/atlas.json',
                '../trapping/interval.hpp','../weight.json'):
        path = (FLOW/key).resolve()
        check(sha256(path.read_bytes()).hexdigest()==hashes[str(path.relative_to(ROOT))], key)
    sys.path.insert(0,str(FLOW))
    import nodes
    import solve
    nodes.TMP = solve.TMP = folder.parent.parent
    paths = json.loads((FLOW/'paths.json').read_bytes())
    pins = json.loads((FLOW/'receipt.json').read_bytes())['sha256']
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work/'extend').mkdir()
        for key in ('cost.json','extend/extension.ndjson'):
            b = (folder/key).read_bytes()
            check(sha256(b).hexdigest() == pins[key],key)
            (work/key).write_bytes(b)
        solve.build(work)
        solve.setup(work)
        check(len(paths)==400 and len(solve.boxes)==10685, 'coverage')
        # The released drivers use fork with the preloaded read-only schedule.
        with multiprocessing.get_context('fork').Pool(workers) as pool:
            with target.open('xb') as out, gzip.GzipFile(fileobj=out,filename='',mode='wb',mtime=0) as f:
                f.write(HEADER.encode())
                for i,buf in enumerate(pool.imap(task,paths),start=1):
                    f.write(buf)
                    if i%20==0:
                        print(i,'matching path records',flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stage4', type=Path)
    ap.add_argument('output', type=Path, help='New .csv.gz (must not exist)')
    ap.add_argument('--workers',type=int, default=8)
    args = ap.parse_args()
    run(args.stage4.resolve(), args.output, args.workers)
