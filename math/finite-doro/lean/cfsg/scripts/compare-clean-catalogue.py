#!/usr/bin/env python3
"""Compare the catalogue theorem type and every dependency of a clean statement export.

The reference path contains only the toolchain, packages built in the source
tree, and the standalone Doro modules. Four small definitions are restated
in CleanCatalogue.lean. Resolve the export's numeric references into SHA-256
hashes of the expression DAG, ignoring binder labels. Preserve all theorem
proofs, universe parameters, recursor rules and declaration metadata.
This compares data. Checking proofs is a separate job for the kernel.
"""
import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys

import orjson

HERE = Path(__file__).resolve().parent
LIB = runpy.run_path(str(HERE / 'source-export.py'))
OLD = runpy.run_path(str(HERE / 'source-catalogue.py'))
BASE = OLD['BASE']
WORK = BASE / 'clean-catalogue'
SOURCE = HERE / 'CleanCatalogue.lean'
REF = WORK / 'reference.ndjson'
TARGET = LIB['TARGETS']['catalogue'][1]
CONTROL = 'CleanCatalogue.statement'
require = LIB['require']


def kernel():
    _, env = environment()
    listing = WORK/'targets.txt'
    listing.write_text('CleanCatalogue\n')
    sp.run([sys.executable, '-B', HERE/'source-replay.py', '--source-tree', BASE,
            '--modules', listing, '--log', WORK/'replay.tsv', '--theorem', CONTROL],
           cwd=HERE.parent, env=env, check=True)


def encode(x):
    return orjson.dumps(x, option=orjson.OPT_SORT_KEYS)


def environment():
    tools, env = LIB['toolchain']()
    packages = BASE / 'build/packages'
    paths = [WORK, BASE / 'standalone/lib/lean']
    for path in (BASE / 'logs/path').read_text().strip().split(os.pathsep):
        p = Path(path).resolve()
        if not p.exists() and p == packages / 'Cli/.lake/build/lib/lean':
            continue  # no Cli imports in the required graph
        require(p.is_dir(), f'path does not exist: {p}')
        if p.is_relative_to(packages):
            paths.append(p)
        else:
            require(p in (BASE / 'build/build/lib/lean', (tools.parent / 'lib/lean').resolve()),
                    f'unexpected search directory {path}')
    env.update(LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS='1')
    return tools, env


def fresh():
    tools, env = environment()
    WORK.mkdir(exist_ok=True)
    shutil.copyfile(SOURCE, WORK / SOURCE.name)
    sp.run([tools / 'lean', '-o', 'CleanCatalogue.olean', SOURCE.name], cwd=WORK, env=env, check=True)
    with REF.with_suffix('.part').open('wb') as out:
        sp.run([tools / 'leanexport', 'CleanCatalogue', '--', CONTROL], cwd=WORK,
               env=env, check=True, stdout=out)
    REF.with_suffix('.part').replace(REF)


def declarations(src, focus):
    names, levels, exprs = [()], [sha256(b'zero').digest()], []
    store, statement = {}, None
    file = sha256()

    def decl(x, field=''):
        if type(x) is dict:
            return {k: decl(v, k) for k, v in x.items()}
        if type(x) is list:
            return [decl(i, field) for i in x]
        if field in OLD['NAME_IDS']:
            return names[x]
        if field in OLD['EXPR_IDS']:
            return exprs[x].hex()
        return x

    with src.open('rb') as stream:
        meta = next(stream)
        file.update(meta)
        for raw in stream:
            file.update(raw)
            e = orjson.loads(raw)
            if 'ie' in e:
                require(e['ie'] == len(exprs), 'expression index')
                if 'app' in e:
                    a = e['app']
                    key = b'A' + exprs[a['fn']] + exprs[a['arg']]
                elif 'const' in e:
                    a = e['const']
                    key = b'C' + encode(names[a['name']]) + b''.join(levels[i] for i in a['us'])
                elif 'lam' in e or 'forallE' in e:
                    op = 'lam' if 'lam' in e else 'forallE'
                    a = e[op]
                    key = op.encode() + a['binderInfo'].encode() + exprs[a['type']] + exprs[a['body']]
                elif 'letE' in e:
                    a = e['letE']
                    key = b'L' + exprs[a['type']] + exprs[a['value']] + exprs[a['body']]
                elif 'proj' in e:
                    a = e['proj']
                    key = b'P' + encode([names[a['typeName']], a['idx']]) + exprs[a['struct']]
                elif 'sort' in e:
                    key = b'S' + levels[e['sort']]
                else:
                    del e['ie']
                    require(len(e) == 1 and next(iter(e)) in ('natVal', 'strVal', 'bvar'), 'expr')
                    key = encode(e)
                exprs.append(sha256(key).digest())
            elif 'in' in e:
                require(e['in'] == len(names), 'name index')
                a = e.get('str') or e['num']
                names.append((*names[a['pre']], a.get('str', a.get('i'))))
            elif 'il' in e:
                require(e['il'] == len(levels), 'level index')
                if 'param' in e:
                    key = b'param' + encode(names[e['param']])
                elif 'succ' in e:
                    key = b'succ' + levels[e['succ']]
                else:
                    op = 'max' if 'max' in e else 'imax'
                    key = op.encode() + b''.join(levels[i] for i in e[op])
                levels.append(sha256(key).digest())
            else:
                [(kind, record)] = e.items()
                index = record['types'][0]['name'] if kind == 'inductive' else record['name']
                name = names[index]
                require(name not in store, f'duplicate {name}')
                if name == tuple(focus.split('.')):
                    require(statement is None, 'duplicate statement')
                    require(kind == ('def' if focus == CONTROL else 'thm'), 'statement kind')
                    statement = exprs[record['value' if focus == CONTROL else 'type']].hex()
                else:
                    store[name] = (kind, sha256(encode(decl(e))).hexdigest())
    require(statement, 'missing statement')
    return store, statement, file.hexdigest(), meta


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--existing', action='store_true', help='reuse the local reference')
    ap.add_argument('--kernel', action='store_true', help='replay the clean module and trace its axioms')
    args = ap.parse_args()
    (WORK / 'match.json').unlink(missing_ok=True)
    if not args.existing:
        fresh()
    require((WORK / SOURCE.name).read_bytes() == SOURCE.read_bytes(), 'reference source changed')
    if args.kernel:
        kernel()
    expected, formula, ref_hash, meta = declarations(REF, CONTROL)
    print('Fresh statement', formula, len(expected), flush=True)
    actual, result, orig_hash, version = declarations(OLD['SRC'], TARGET)
    require(orig_hash == OLD['ORIGINAL'] and meta == version, 'wrong export or toolchain')
    require(formula == result, 'statement changed')
    missing = expected.keys() - actual.keys()
    changed = [n for n in expected.keys() & actual.keys() if actual[n] != expected[n]]
    for label, issues in [('missing', missing), ('changed', changed)]:
        print(label, len(issues), Counter(expected[n][0] for n in issues), list(issues)[:5])
    require(not missing and not changed, 'dependency mismatch')
    digest = sha256(encode(sorted(expected.items(), key=lambda kv: encode(kv[0])))).hexdigest()
    info = dict(target=TARGET, source_sha256=OLD['file_hash'](SOURCE), original_sha256=orig_hash,
                reference_sha256=ref_hash, statement_dag_sha256=formula, dependencies_sha256=digest,
                matched=len(expected), by_kind=Counter(k for k, _ in expected.values()))
    LIB['report'](WORK / 'match.json', info)
    print(info)


if __name__ == '__main__':
    main()
