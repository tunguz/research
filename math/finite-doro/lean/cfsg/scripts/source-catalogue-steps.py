#!/usr/bin/env python3
"""Split four certificate computations into typed implications for stock con-ron.

The step proofs are ordinary lambda terms. For any tail T, a proof that
runHexR finishes on T in the new state is also a proof it finishes on
prefix ++ T in the previous state. Definitional equality only has to
consume one prefix at a time. No new theorem, axiom or native computation
is used. The entire resulting stream is submitted to the external kernel.
"""
from bisect import bisect_left
from pathlib import Path
import argparse
import json
import runpy
import orjson

HERE = Path(__file__).resolve().parent
old = runpy.run_path(str(HERE/'source-catalogue.py'))
require = old['require']
CHAINS = old['CHAINS']
# Relative to this exact input digest. Fields are the allHR theorem name ID,
# hex digits per entry, entries per row, packed bit width, rows, and step size.
CHECKS = [(1383801, 3, 1755, 11, 96, 1755), (1401726, 4, 8775, 14, 6, 975),
          (1401758, 3, 2925, 12, 6, 975), (1401776, 3, 8775, 12, 2, 975)]
EQ_BOOL, TRUE, REFL_TRUE, NIL = 2199, 1929, 2661, 98986
HEX, RUN_NAME, SHIFT_NAME = 47973927, 1383572, 4045
LIST_CHAR = old['LIST_CHAR']


class Builder:
    def __init__(self, emit, last):
        self.emit, self.last = emit, last

    def expression(self, **fields):
        self.last += 1
        self.emit({'ie': self.last, **fields})
        return self.last

    def const(self, name):
        return self.expression(const={'name': name, 'us': []})

    def app(self, fn, *args):
        for arg in args:
            fn = self.expression(app={'fn': fn, 'arg': arg})
        return fn

    def bind(self, domain, body, kind='lam'):
        return self.expression(**{kind: dict(binderInfo='default', type=domain, body=body, name=0)})

    def pi(self, domain, body):
        return self.bind(domain, body, 'forallE')

    def nat(self, number):
        return self.expression(natVal=str(number))

    def proof(self, spec, letters, suffixes, args, hex_id, run_id):
        _, digits, size, width, rows, length = spec
        chars, d, n, w, count, table = args
        head = self.app(self.const(run_id), d, n, w, count, table)
        shift = self.const(SHIFT_NAME)
        zero = self.nat(0)
        v0, v1 = self.expression(bvar=0), self.expression(bvar=1)

        def state(tail, j, k):
            # At a row boundary the decoder reloads the packed integer.
            rest = self.app(table, self.nat(j))
            if k:
                rest = self.app(shift, rest, self.nat(k*width))
            val = self.app(head, tail, self.nat(j), self.nat(k), zero, zero, rest)
            return self.app(EQ_BOOL, val, TRUE)

        def implication(after, before):
            # ((fun (p : ∀ T : List Char, after T → before T) => p)
            #   (fun T h => h)). The explicit type makes the checker
            # verify the transition for an arbitrary uninspected tail.
            typ = self.pi(LIST_CHAR, self.pi(after, before))
            return self.app(self.bind(typ, v0), self.bind(LIST_CHAR, self.bind(after, v0)))

        require(len(letters) == digits*size*rows and len(suffixes)*length == size*rows,
                'wrong decomposition')
        result = REFL_TRUE
        for index, suffix in enumerate(suffixes):
            j, k = divmod(size*rows-(index+1)*length, size)
            j2, k2 = divmod(j*size+k+length, size)
            tail = v1
            for ch in letters[index*digits*length:(index+1)*digits*length]:
                tail = self.app(ch, tail)
            step = implication(state(v0, j2, k2), state(tail, j, k))
            result = self.app(step, suffix, result)
        goal = self.app(EQ_BOOL, self.app(hex_id, v1, d, n, w, count, table), TRUE)
        return self.app(implication(state(v0, 0, 0), goal), chars, result)


def generate(out):
    source = old['SRC']
    require(old['file_hash'](source) == old['ORIGINAL'], 'changed input')
    out.mkdir(exist_ok=True, parents=True)
    dest = out/'export.ndjson'
    require(not dest.exists(), 'choose a fresh output directory')
    tmp = out/'export.part'
    cuts = [i for (lo, hi), (_, digits, n, w, rows, gap) in zip(CHAINS, CHECKS)
            for i in range(lo + gap*digits - 1, hi, gap*digits)]
    names = {cut: old['LAST_NAME'] + j for j, cut in enumerate(cuts, 1)}
    blocks = []

    def expr_id(v):
        return v + bisect_left(cuts, v) + sum(b['count'] for b in blocks if b['after'] < v)

    def shift(v, key=''):
        if isinstance(v, dict):
            return {k: shift(val, k) for k, val in v.items()}
        if isinstance(v, list):
            return [shift(val, key) for val in v]
        if type(v) is int and v > old['LAST_NAME']:
            if key in old['NAME_IDS']:
                return v + len(cuts)
            if key in old['EXPR_IDS']:
                return expr_id(v)
            require(key == 'i', f'unexpected numeric field {key}')
        return v

    with source.open('rb') as f, tmp.open('xb') as g:
        def emit(row):
            g.write(orjson.dumps(row)+b'\n')

        f.seek(old['PREFIX'])
        f.readline()
        pos = f.tell()
        f.seek(0)
        while pos:
            buf = f.read(min(pos, 1 << 23))
            require(buf, 'truncated input')
            pos -= len(buf)
            g.write(buf)
        for cut, name in names.items():
            emit({'in': name, 'str': {'pre': 0, 'str': f'DoroTail_{cut}'}})
        last = CHAINS[0][0]
        letters = [12588 if last == 12591 else 47431318]
        suffixes = [NIL]
        apps = {}
        current = 0
        prev = None
        done = 0
        for line in f:
            r = orjson.loads(line)
            new = shift(r)
            i = r.get('ie')
            if i is not None:
                require(i == last+1, 'bad sequence')
                last = i
                if current < len(CHAINS):
                    lo, hi = CHAINS[current]
                    if lo <= i <= hi:
                        require(r['app']['arg'] == (NIL if i == lo else i-1), 'wrong suffix')
                        letters.append(new['app']['fn'])
                    elif 'app' in r:
                        apps[i] = r['app']
            if prev is not None:
                require(i == prev+1 and r['app']['arg'] == prev, 'wrong cut')
                new['app']['arg'] += 1
                prev = None
            if current < len(CHECKS) and r.get('thm', {}).get('name') == CHECKS[current][0]:
                th = r['thm']
                require(th['value'] == REFL_TRUE, 'expected Bool reflexivity')
                idx = th['type']
                require(apps[idx]['arg'] == TRUE, 'wrong right side')
                outer = apps[apps[idx]['fn']]
                require(outer['fn'] == EQ_BOOL, 'wrong equality')
                head, args = outer['arg'], []
                for _ in range(6):
                    args.insert(0, expr_id(apps[head]['arg']))
                    head = apps[head]['fn']
                require(head == HEX, 'wrong decoder')
                start = expr_id(last)
                b = Builder(emit, start)
                pf = b.proof(CHECKS[current], letters, suffixes, args, expr_id(HEX),
                             shift(RUN_NAME, 'name'))
                new['thm']['value'] = pf
                blocks.append(dict(name=th['name'], after=last, first=start+1,
                                   last=pf, count=pf-start, steps=len(suffixes)))
                current += 1
                letters, suffixes, apps = [], [NIL], {}
            emit(new)
            if i in names:
                name = names[i]
                emit({'def': dict(all=[name], hints={'regular': 0}, levelParams=[], name=name,
                                  safety='safe', type=LIST_CHAR, value=new['ie'])})
                emit({'const': {'name': name, 'us': []}, 'ie': new['ie']+1})
                suffixes.append(new['ie']+1)
                prev = i
                done += 1
        require(done == len(names) and current == 4, 'missing proofs or suffixes')
    tmp.replace(dest)
    result = dict(source_sha256=old['ORIGINAL'], sha256=old['file_hash'](dest),
                  aliases=done, proofs=blocks, chains=CHAINS, bytes=dest.stat().st_size)
    (out/'factor.json').write_text(json.dumps(result, indent=2)+'\n')
    print(result, flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path)
    ap.add_argument('--isolated', action='store_true',
                    help='use the smaller four-theorem control export')
    args = ap.parse_args()
    out = old['BASE']/'steps/catalogue'
    if args.isolated:
        out = old['BASE']/'row-controls'
        old.update(SRC=out/'all.ndjson', LAST_NAME=2434, PREFIX=831728,
                   ORIGINAL='a7cdbfc64b4fe9d8abdd2734c2a89d0b1d1566c63f7d8aa18b5d8b6e13140790')
        EQ_BOOL, TRUE, REFL_TRUE, NIL = 1494, 47, 1882, 12590
        HEX, RUN_NAME, SHIFT_NAME, LIST_CHAR = 519251, 2283, 1061, 11912
        CHAINS = [(12591, 518030), (519263, 729862), (729932, 782581), (782650, 835299)]
        CHECKS = [(n, *row[1:]) for n, row in zip([2533, 2545, 2556, 2562], CHECKS)]
    generate(args.out or out)
