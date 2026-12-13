#!/usr/bin/env python3
"""Exercise the statement comparison on small export perturbations."""
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import orjson

api = runpy.run_path(str(Path(__file__).with_name("compare-clean-catalogue.py")))
source = api['BASE'] / 'exports/controls/positive.ndjson'
require = api['require']


def test():
    raw = source.read_bytes().splitlines()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'control.ndjson'

        def modified(tag=None, change=None):
            data = list(map(orjson.loads, raw))
            if tag:
                change(next(obj[tag] for obj in data if tag in obj))
            path.write_bytes(b''.join(orjson.dumps(rec) + b'\n' for rec in data))
            return api['declarations'](path, 'Eq.symm')[:2]

        result = modified()
        require(modified('forallE', lambda e: e.update(name=0)) == result, 'binder rename')
        for label, tag, change in [
                ('axiom type', 'axiom', lambda e: e.update(type=0)),
                ('theorem type', 'thm', lambda e: e.update(type=0)),
                ('definition body', 'def', lambda e: e.update(value=0)),
                ('universe order', 'def', lambda e: e.update(levelParams=[])),
                ('constructor type', 'inductive', lambda e: e['ctors'][0].update(type=0)),
                ('recursor body', 'inductive', lambda e: e['recs'][0]['rules'][0].update(rhs=0)),
                ('bound variable', 'forallE', lambda e: e.update(body=0))]:
            require(modified(tag, change) != result, label + ' mutation undetected')
            print('Detected', label)
        print('Binder rename preserved. Seven mutations distinguished.')


if __name__ == '__main__':
    test()
