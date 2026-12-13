#!/usr/bin/env python3
"""Check the small archived receipts without opening a build or replaying a proof."""
from pathlib import Path
import argparse
import runpy
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
API = runpy.run_path(str(HERE / 'catalogue-evidence.py'))
read, require, digest = API['read'], API['require'], API['digest']
verify = API['check_phases']
ORIGINAL = API['factor']['ORIGINAL']
STOCK = '78d2a90096e99746ae85d7f657c87d7bae604bf5d12659ee57bcd47ff0982dcf'
TARGET = 'Doro.Imported.finiteDoro_of_catalogue'


def saved(folder):
    a = read(folder / 'results.json')
    proof, ref = a['original'], a['clean_reference']
    require(a['theorem'] == ref['target'] == proof['target'] == TARGET, 'wrong target')
    require(proof['sha256'] == ORIGINAL == ref['original_sha256'], 'wrong proof input')
    require(proof['statement_verified'] and proof['statement_sha256'] ==
            '08cf5489a06d08dc1105ee183a0428265f4406e97335ef9ab21f84ed8c56425a'
            and proof['doro_digest'] == API['api']['DORO_DIGEST']
            and proof['axioms'] == sorted(API['api']['AXIOMS']), 'wrong statement')
    require(ref['matched'] == sum(ref['by_kind'].values()) == 57991
            and ref['source_sha256'] == digest(HERE / 'CleanCatalogue.lean') and
            ref['dependencies_sha256'] == '7e63270fa16f3010a90b4f790ac31a7c4f193316c866d6ee85a4431bf2f7895c',
            'reference changed')
    require(ref['kernel_log_sha256'] == digest(folder/'clean-kernel.tsv') and
            ref['kernel_audit'][:2] == ['CleanCatalogue.statement', '59338'], 'wrong type audit')
    checks = a['successful_checks']
    original = checks['modified-original']
    require(original['pin'] == 'cb54c9a4e5f604a678b0230f96b8358b9fd73c82'
            and original['patch_sha256'] == digest(folder/'high-fuel.patch') ==
            'd1ec05b40b1caef8d7e144af751d81a5f00c400715e5fd2ab39024ee9626acbe', 'wrong patch')
    for tag, code in [('positive', 0), ('negative', 1)]:
        control = original[tag]
        log = folder/(tag+'.log')
        require(control['exit'] == code and digest(log) == control['log_sha256']
                and control['verdict'] == log.read_text().splitlines()[-1], 'control mismatch')
    require('rejected: type mismatch' in original['negative']['verdict']
            and 'accepted 8 declarations' in original['positive']['verdict'], 'bad control')
    for label, export, total, pending in [
            ('modified-original', ORIGINAL, 207969, 205983),
            ('stock-literals', STOCK, 208151, 206165)]:
        require(label in checks, f'missing successful run {label}')
        record = checks[label]
        log = folder / (label+'.log')
        require(record['exit'] == 0 and record['target'] == TARGET and '--verified' in record['options']
                and record['sha256'] == export and record['log_sha256'] == digest(log),
                f'bad receipt {label}')
        if label == 'stock-literals':
            require(record['checker_sha256'] == read(folder.parent/'toolchain.json')['sha256']['con-ron']
                    and a['inverse']['identical_after_inverse'] and
                    a['inverse']['candidate_sha256'] == a['literal_expansion']['sha256'] == STOCK and
                    a['inverse']['steps_sha256'] == a['comparison']['candidate_sha256'] and
                    a['comparison']['original_sha256'] == ORIGINAL and
                    a['comparison']['identical_after_alias_expansion_and_four_proof_restorations']
                    and a['literal_expansion']['statement'] == proof['statement'], 'bad stock evidence')
        verify(log, total + 30, pending, total)
        print('Verified saved receipt', label, total, 'accepted records')
    with TemporaryDirectory() as tmp:
        text = (folder/'modified-original.log').read_text()
        changed = Path(tmp)/'bad.log'
        for value in ('accepted 207969', 'check done: 205983/205983', '30 generated records',
                      'install done: 207999/207999'):
            changed.write_text(text.replace(value, 'incorrect'))
            try:
                verify(changed, 207999, 205983, 207969)
            except ValueError:
                continue
            raise ValueError('missed corruption of ' + value)
        print('Rejected four altered logs')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, default=HERE.parent/'source-checks-2026-12-11/catalogue')
    saved(ap.parse_args().out)
