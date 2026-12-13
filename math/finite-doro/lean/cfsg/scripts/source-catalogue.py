#!/usr/bin/env python3
"""Factor four very deep List Char terms in the pinned catalogue export.

Each added definition abbreviates a closed suffix of a list. A fresh
constant replaces just the next cons cell's reference to that suffix.
Do not apply to any other version of the input. Run test-source-catalogue.py
for independent expansion and comparison with the original export.
"""
import argparse
from bisect import bisect_left
from hashlib import sha256
from pathlib import Path
import json
try:
    from orjson import loads, dumps
except ImportError:
    from json import loads

    def dumps(obj):
        return json.dumps(obj, ensure_ascii=False, separators=(',', ':')).encode()


BASE = Path(__file__).resolve().parents[1] / '.lake/source'
SRC = BASE / 'exports/catalogue/export.ndjson'
ORIGINAL = '43427b278aede95d682f4821cc0cf044aaf6b0df365495b84286764da10f705a'
PREFIX = 2687160987
LAST_NAME = 1382803
LIST_CHAR = 7715
# Inclusive ranges of the four List.cons chains, in original expression IDs.
CHAINS = [(47431319, 47936758), (48448021, 48658620),
          (48659039, 48711688), (48712567, 48765216)]
NAME_IDS = {'in', 'pre', 'name', 'typeName', 'induct', 'ctor', 'all', 'ctors', 'levelParams'}
EXPR_IDS = {'ie', 'arg', 'fn', 'type', 'body', 'value', 'struct', 'rhs'}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def file_hash(path):
    with path.open('rb') as f:
        h = sha256()
        while buf := f.read(1 << 22):
            h.update(buf)
        return h.hexdigest()


def factor(out, step):
    require(file_hash(SRC) == ORIGINAL, 'wrong source export')
    require(1000 <= step <= 40000, 'unsupported suffix length')
    cuts = [i for lo, hi in CHAINS for i in range(lo + step - 1, hi, step)]
    # Emit all new names before any other original name appears.
    names = {old: LAST_NAME + i for i, old in enumerate(cuts, 1)}

    def shift(t, key=''):
        if isinstance(t, dict):
            return {k: shift(v, k) for k, v in t.items()}
        if isinstance(t, list):
            return [shift(v, key) for v in t]
        if type(t) is int and t > LAST_NAME:
            if key in NAME_IDS:
                return t + len(cuts)
            if key in EXPR_IDS:
                return t + bisect_left(cuts, t)
            require(key == 'i', f'unknown numeric field {key}')
        return t

    out.mkdir(parents=True, exist_ok=True)
    dest = out / 'export.ndjson'
    require(not dest.exists(), 'choose a fresh output directory')
    tmp = out / 'export.part'
    with SRC.open('rb') as f, tmp.open('xb') as g:
        def emit(v):
            g.write(dumps(v) + b'\n')

        f.seek(PREFIX)
        f.readline()
        n = f.tell()
        f.seek(0)
        while n:
            buf = f.read(min(1 << 23, n))
            require(buf, 'truncated input')
            g.write(buf)
            n -= len(buf)
        require(loads(f.peek().split(b'\n')[0])['ie'] == CHAINS[0][0]+1, 'bad prefix')
        for old, name in names.items():
            emit({'in': name, 'str': {'pre': 0, 'str': f'DoroTail_{old}'}})
        done = 0
        previous = None
        for line in f:
            record = loads(line)
            index = record.get('ie')
            new = shift(record)
            if previous is not None:
                require(index == previous+1 and record['app']['arg'] == previous, 'bad list')
                new['app']['arg'] += 1
                previous = None
            emit(new)
            if index in names:
                name = names[index]
                require(new['ie'] == index + done and 'app' in new, 'bad cut')
                emit({'def': {'all': [name], 'hints': {'regular': 0}, 'levelParams': [],
                              'name': name, 'safety': 'safe', 'type': LIST_CHAR, 'value': new['ie']}})
                emit({'const': {'name': name, 'us': []}, 'ie': new['ie'] + 1})
                done += 1
                previous = index
        require(previous is None and done == len(names), 'missing cuts')
    tmp.replace(dest)
    result = dict(source_sha256=ORIGINAL, sha256=file_hash(dest), block_size=step,
                  aliases=done, chains=CHAINS, bytes=dest.stat().st_size)
    (out/'factor.json').write_text(json.dumps(result, indent=2)+'\n')
    print(result, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=BASE/'factored/catalogue')
    parser.add_argument('--step', type=int, default=8192)
    args = parser.parse_args()
    factor(args.out, args.step)
