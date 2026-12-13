#!/usr/bin/env python3
"""Match freshly elaborated premise bodies against the pinned proof export."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess as sp

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / '.lake/source'
EXPORT = BASE / 'exports/catalogue'
WORK = BASE / 'check-inputs'
INPUTS = {
    'classification': 'TauCeti.ClassificationStatement',
    'conjugations': 'CFSG.ComponentClassification.OuterAutomorphisms.inner',
    'quotient': 'CFSG.ComponentClassification.OuterAutomorphisms.Outer',
    'sporadic': 'CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo',
    'bound': 'Doro.Imported.SporadicBound',
}
CONTROL = 'CheckCatalogueInputs'
api = runpy.run_path(str(HERE / 'source-export.py'))
expected = runpy.run_path(str(HERE / 'source-catalogue.py'))
digest = expected['file_hash']
require = api['require']


def scan(path, names):
    # Reuse the expression decoder that resolves numeric references and
    # removes binder names in the source export audit.
    parser = api['scan']
    definitions = {tuple(n.split('.')) for n in names}
    with path.open('rb') as f:
        result, _ = parser(f, definitions=definitions)
    found = result['doro_definitions']
    require(found.keys() == set(names), f'missing definitions {set(names) - found.keys()}')
    return found, result['sha256']


def main():
    tools, env = api['toolchain']()
    WORK.mkdir(exist_ok=True)
    search = (EXPORT / 'lean_path.txt').read_text().strip()
    env['LEAN_PATH'] = str(WORK) + ':' + search
    file = HERE / (CONTROL + '.lean')
    shutil.copyfile(file, WORK / file.name)
    sp.run([tools / 'lean', '-o', CONTROL+'.olean', file.name], env=env, cwd=WORK, check=True)
    controls = ['CatalogueControl.' + key for key in INPUTS]
    path = WORK / 'controls.ndjson'
    with path.open('wb') as out:
        sp.run([tools / 'leanexport', CONTROL, '--', *controls], cwd=WORK, env=env,
               stdout=out, check=True)
    refs, ref_hash = scan(path, controls)
    print('Reference', refs, flush=True)
    actual, actual_hash = scan(EXPORT / 'export.ndjson', INPUTS.values())
    require(actual_hash == expected['ORIGINAL'], 'original export changed')
    print('Export', actual, flush=True)
    for key, target in INPUTS.items():
        require(refs['CatalogueControl.'+key] == actual[target], 'mismatch at ' + target)
    report = dict(source_sha256=digest(file), reference_sha256=ref_hash,
                  original_sha256=actual_hash, matched_definitions=actual)
    api['report'](WORK / 'receipt.json', report)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
