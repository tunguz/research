#!/usr/bin/env python3
"""Collect only successful catalogue checks with matching target, export and tool hashes."""
from datetime import datetime
from hashlib import sha256
from pathlib import Path
import argparse
import json
import runpy
import shutil
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / '.lake/source'
ORIGINAL = BASE / 'exports/catalogue'
FACTORED = BASE / 'factored/catalogue'
CONTROL = BASE / 'parallel-paranoid'
api = runpy.run_path(str(HERE/'source-export.py'))
factor = runpy.run_path(str(HERE/'source-catalogue.py'))
require = api['require']
digest = factor['file_hash']
report = api['report']
# Canonical digest of the five (premise name, normalized type and body hash)
# pairs from check-catalogue-inputs.py on the original proof.
PREMISES = '0bec4439e1f98ffce672f54620a56749b1930b2c34d51cabfda316a84e77973b'


def read(path):
    return json.loads(path.read_text())


def check_phases(log, n, m, records):
    text = log.read_text()
    # The fold includes 30 extra declarations generated for Lean.Syntax.
    require(n == records + 30 and 'Lean.Syntax (30 generated records,' in text,
            'unexpected generated records')
    require(f'install done: {n}/{n} declarations installed, {m} checks pending' in text,
            'missing completed installation')
    require(f'check done: {m}/{m}' in text and 'failed at' not in text, 'incomplete proof checking')
    require(text.splitlines()[-1] == f'con-ron: accepted {records} declarations (--verified)',
            'missing final acceptance or wrong record count')


def catalogue(out):
    out.mkdir(parents=True, exist_ok=True)
    a, b = [read(d/'audit.json') for d in (ORIGINAL, FACTORED)]
    tools, _ = api['toolchain']()
    expected = api['TARGETS']['catalogue'][1]
    required = '08cf5489a06d08dc1105ee183a0428265f4406e97335ef9ab21f84ed8c56425a'
    require(a['sha256'] == factor['ORIGINAL'], 'unrecognized export')
    for d, data in ((ORIGINAL, a), (FACTORED, b)):
        require(data['sha256'] == digest(d/'export.ndjson'), 'changed input')
        require(data['statement_verified'] and data['statement_sha256'] == required and
                data['target'] == expected and data['theorem_record']['value'] > 0 and
                data['axioms'] == sorted(api['AXIOMS']) and data['doro_digest'] == api['DORO_DIGEST'],
                'wrong target, definitions, or axioms')
    for k in a.keys() - {'counts','bytes','sha256','theorem_record'}:
        require(a[k] == b[k], f'different {k}')
    for k in a['counts']:
        require(b['counts'][k]-a['counts'][k] == (98 if k in ('expr','def') else 0), f'wrong {k}')
    v = read(CONTROL/'validation.json')
    require(v['original_sha256'] == a['sha256'] and v['factored_sha256'] == b['sha256'] and
            v['structural_equality'] and v['expanded_aliases'] == 98 and v['positive_control']
            and v['rejected_corruptions'] >= 11, 'missing expansion check')
    steps = read(BASE / 'steps/catalogue/audit.json')
    proof_check = read(BASE / 'steps/validation.json')
    require(steps['sha256'] == digest(BASE/'steps/catalogue/export.ndjson') == proof_check['candidate_sha256']
            and a['sha256'] == proof_check['original_sha256'], 'changed proof export')
    for k in a.keys() - {'counts','bytes','sha256','theorem_record'}:
        require(a[k] == steps[k], f'different {k} in step proofs')
    require(proof_check['identical_after_alias_expansion_and_four_proof_restorations']
            and proof_check['expanded_aliases'] == 182 and proof_check['inserted_axioms'] == 0
            and len(proof_check['proof_substitutions']) == 4 and
            all(proof_check[c]['positive_control'] and proof_check[c]['rejected_corruptions'] >= 10
                for c in ['alias_controls','proof_controls']), 'unverified proof substitutions')
    for k in a['counts']:
        added = {'expr': 182 + proof_check['inserted_proof_expressions'], 'def': 182}.get(k, 0)
        require(steps['counts'][k]-a['counts'][k] == added, f'wrong {k} in step proofs')
    literal = BASE/'literals/catalogue'
    expanded = read(literal/'audit.json')
    inverse = read(literal.parent/'validation.json')
    for k in steps.keys() - {'bytes', 'sha256'}:
        require(steps[k] == expanded[k], f'changed {k} in literal expansion')
    require(expanded['sha256'] == digest(literal/'export.ndjson') == inverse['candidate_sha256']
            and inverse['steps_sha256'] == steps['sha256'] and inverse['identical_after_inverse']
            and inverse['literal_controls'] == dict(positive_control=True, rejected_corruptions=7)
            and inverse['decoded_characters'] == 821340 and
            [r['length'] for r in inverse['expansions']] == [505440, 210600, 52650, 52650],
            'unverified string expansion')
    rows = BASE/'row-controls'
    isolated = read(rows/'factor.json')
    require(isolated['source_sha256'] == digest(rows/'all.ndjson')
            and isolated['sha256'] == digest(rows/'export.ndjson')
            and (rows/'stock/status').read_text().strip() == '0'
            and [p['steps'] for p in isolated['proofs']] == [96, 54, 18, 18], 'isolated proof mismatch')
    log = rows/'stock/checker.log'
    require('check done: 633/633' in log.read_text()
            and log.read_text().splitlines()[-1] == 'con-ron: accepted 686 declarations (--verified)',
            'missing isolated acceptance')
    isolated['log_sha256'] = digest(log)
    shutil.copyfile(log, out/'four-proofs.log')
    inputs = read(BASE/'check-inputs/receipt.json')
    pairs = sorted(inputs['matched_definitions'].items())
    require(inputs['original_sha256'] == a['sha256'] and len(pairs) == 5 and
            sha256(api['compact'](pairs).encode()).hexdigest() == PREMISES and
            inputs['reference_sha256'] == digest(BASE/'check-inputs/controls.ndjson') and
            inputs['source_sha256'] == digest(HERE/'CheckCatalogueInputs.lean'), 'premise mismatch')
    ref = BASE/'clean-catalogue'
    clean = read(ref/'match.json')
    require(clean['target'] == expected and clean['original_sha256'] == a['sha256'] and
            clean['reference_sha256'] == digest(ref/'reference.ndjson') and
            clean['source_sha256'] == digest(HERE/'CleanCatalogue.lean') and
            clean['matched'] == sum(clean['by_kind'].values()) == 57991 and
            clean['dependencies_sha256'] == '7e63270fa16f3010a90b4f790ac31a7c4f193316c866d6ee85a4431bf2f7895c'
            and clean['statement_dag_sha256'] == 'ca2066f75c487fc8d95d28d617e36974351b10fee22440208d0ae60f36ee0b10',
            'wrong clean reference')
    kernel = (ref/'replay.tsv').read_text().splitlines()
    [origin] = [r for r in kernel if r.startswith('ORIGIN\t')]
    [audit] = [r for r in kernel if r.startswith('AUDIT\t')]
    require('\tTauCeti=1040' in origin and '\tDoroPilot=1' in origin and
            'CFSG=' not in origin and 'Certificates=' not in origin and
            audit.startswith('AUDIT\tCleanCatalogue.statement\t59338\t') and
            sorted(audit.split('\t')[-1].removeprefix('#[').removesuffix(']').split(', ')) ==
            sorted(api['AXIOMS']) and 'DONE\t1' in kernel and
            kernel[-1].startswith('SUCCESS\tmodules=1\tdeclarations=5\t'), 'wrong type audit')
    portable = out/'clean-kernel.tsv'
    portable.write_text(''.join(line+'\n' for line in kernel
                               if line.split('\t')[0] not in ['PLAN', 'SOURCE_TREE', 'LEAN_PATH']))
    clean['kernel_log_sha256'] = digest(portable)
    clean['kernel_audit'] = audit.split('\t')[1:]
    again = BASE/'reexport/catalogue'
    if (again/'audit.json').exists():
        require(read(again/'audit.json') == a and digest(again/'export.ndjson') == a['sha256'],
                'repeated export differs')
        clean['repeat_export_sha256'] = a['sha256']
    checks = {}
    for label, name, folder, file, log, data in [
            ('stock-literals', 'con-ron', 'stock-literals', 'receipt.json', 'checker.log', expanded),
            ('stock-steps', 'con-ron', 'stock-steps', 'receipt.json', 'checker.log', steps),
            ('stock-original', 'leanchecker', 'stock-original', 'receipt.json', 'checker.log', a),
            ('paranoid', 'leanchecker-paranoid', 'parallel-paranoid', 'leanchecker-paranoid.json',
             'leanchecker-paranoid.txt', a),
            ('nanoda', 'nanoda', 'parallel-paranoid', 'nanoda.json', 'nanoda.txt', a)]:
        path = BASE/folder
        if not (path/file).is_file():
            continue
        r = read(path/file)
        binary = tools / ('nanoda_bin' if name == 'nanoda' else name)
        require(r['exit'] == 0 and r['target'] == expected and r['sha256'] == data['sha256'] and
                r['checker'] == name and r['checker_sha256'] == digest(binary) and
                r['log_sha256'] == digest(path/log), 'incorrect receipt: '+label)
        api['require_acceptance'](name, path/log)
        if name == 'con-ron':
            require('--verified' in r['options'], 'wrong checker mode')
            check_phases(path/log, 208181, 206165, 208151)
        if name == 'nanoda':
            cfg = r['config']
            require(cfg['unpermitted_axiom_hard_error'] and
                    cfg['permitted_axioms'] == sorted(api['AXIOMS']), 'unexpected axiom policy')
            cfg['export_file_path'] = 'exports/catalogue/export.ndjson'
        checks[label] = r
        shutil.copyfile(path/log, out/(label+'.log'))
    high = BASE/'high-fuel2'
    if (high/'receipt.json').exists():
        sp.run([sys.executable, '-B', HERE/'source-high-fuel2.py', '--audit', '--out', high], check=True)
        r = read(high/'receipt.json')
        require(r['sha256'] == a['sha256'] and r['target'] == expected and r['exit'] == 0,
                'wrong high-fuel receipt')
        diff = sp.check_output(['git', 'diff', '--no-ext-diff', 'HEAD'], cwd=high/'con-ron')
        require(diff == (high/'high.patch').read_bytes(), 'checker patch differs from checkout')
        check_phases(high/'catalogue.log', 207999, 205983, 207969)
        checks['modified-original'] = r
        shutil.copyfile(high/'catalogue.log', out/'modified-original.log')
        shutil.copyfile(high/'high.patch', out/'high-fuel.patch')
        for control in ['positive', 'negative']:
            shutil.copyfile(high/(control+'.log'), out/(control+'.log'))
    unsuccessful = read(BASE/'stock-factored/exit.json')
    stopped = BASE/'stock-factored/checker.log'
    require(unsuccessful['exit'] == 3 and unsuccessful['sha256'] == b['sha256'] and
            unsuccessful['log_sha256'] == digest(stopped) and
            'fuel exhausted: defeq loop [at thm CertificateChecks.KernelMisc.TitsText.allHR,' in
            stopped.read_text(), 'wrong record for earlier attempt')
    shutil.copyfile(stopped, out/'factored-incomplete.log')
    stop = BASE/'stock-steps'
    whnf = read(stop/'exit.json')
    require(whnf['exit'] == 3 and whnf['sha256'] == steps['sha256'] and
            whnf['log_sha256'] == digest(stop/'checker.log') and
            'fuel exhausted: whnfCore [at thm CertificateChecks.KernelMisc.TitsText.eq,' in
            (stop/'checker.log').read_text(), 'missing string reduction limit')
    shutil.copyfile(stop/'checker.log', out/'steps-incomplete.log')
    result = dict(as_of=datetime.now().astimezone().isoformat(timespec='seconds'), theorem=expected,
                  statement=a['statement'], original=a, inputs=inputs, clean_reference=clean,
                  first_attempt=dict(audit=b, expansion=v, status=unsuccessful),
                  step_proofs=steps, comparison=proof_check, steps_exit=whnf, isolated=isolated,
                  literal_expansion=expanded, inverse=inverse, successful_checks=checks)
    report(out/'results.json', result)
    require(checks, 'no successful catalogue receipts yet')
    print('Confirmed', expected, sorted(checks))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, default=HERE.parent/'source-checks-2026-12-11/catalogue')
    catalogue(ap.parse_args().out)
