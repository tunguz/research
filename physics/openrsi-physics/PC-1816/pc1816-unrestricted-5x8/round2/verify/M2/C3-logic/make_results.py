#!/usr/bin/env python3
"""Verifier C3-logic: collate all checks into results.json."""
import collections
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def jl(fn):
    p = os.path.join(HERE, fn)
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    audit = json.load(open(os.path.join(HERE, 'audit_lib.json')))
    ind = json.load(open(os.path.join(HERE, 'indep_check_P5.json')))
    indc = json.load(open(os.path.join(HERE, 'indep_check_casesplit.json')))
    man = json.load(open(os.path.join(HERE, 'casesplit_manifest.json')))
    cp = jl('closure_probe.jsonl')
    sp = jl('singleton_probe_all.jsonl')
    dp = jl('deep_split_probe.jsonl')
    mut = json.load(open(os.path.join(HERE, 'mutate.json'))) if os.path.exists(os.path.join(HERE, 'mutate.json')) else None
    rerun = open(os.path.join(HERE, 'rerun_check_coinc.log')).read().strip().splitlines()[-1]
    rerun_cs = open(os.path.join(HERE, 'check_coinc_casesplit.log')).read().strip().splitlines()[-1]
    t3 = [r for r in cp if r['T3_all_cases_close']]
    t3_src = collections.Counter(r['file'].split('_')[0] for r in t3)
    deep_unc = [r for r in dp if r['unconditional']]
    deep_src = collections.Counter(r['file'].split('_')[0] for r in deep_unc)
    res = {
        'claim': 'C3 (track M2): archived 5x8 cores re-certified for the coincident-ray model',
        'verifier': 'C3-logic (line-by-line audit of reasoning and code)',
        'reproduction': {
            'track_check_command_rerun': rerun,
            'independent_checker_P5_certs_v2': {'checked': ind['ok'] + ind['failed'], 'ok': ind['ok'], 'failed': ind['failed']},
            'label': 'exact (two independently written checkers accept all 759 certificates)',
        },
        'rule_audit': {
            'transfer': 'PROP(a,b,k): a=lam K^k b; REL(b,c,q) => a^*K^(q-k)c = conj(lam) b^*K^q c = 0. sound',
            'chain': 'a=lam K^k b, b=mu K^l c => a=lam mu K^(k+l) c. sound',
            'eigen': 'K PD => K^k (k!=0) has the eigenspaces of K. sound',
            'perp': 'K^m a and K^p d both orthogonal to span{b, K^j c} (2-dim) => K^m a ~ K^p d => a ~ K^(p-m) d; '
                    'independence from any REL(b,c,r) (b=lam K^j c gives c^*K^(j+r)c>0) or j=0 and (b,c) in N. sound',
            'contradictions': 'PROP&REL on one pair gives b^*K^n b=0; REL(a,a,m); PROP(a,b,0) with (a,b) in N. sound',
            'semantics_vs_model': 'cmodel.py: K=G^{-1} PD (Schmidt rank 3 is a theorem, attack/README 1.1, valid for any POVMs), '
                                  'settings K-orthonormal, e(u,v): u^*v=0, c(u,v): u=lam v. Certificate statement matches; '
                                  'scale-free, so trace-1 vs trace-3 normalization is irrelevant.',
        },
        'archive_audit': audit,
        'closure_probes_on_the_269_certificates_with_N': {
            'n': len(cp),
            'T1_N_empty_closes_with_all_archived_edges_pl4': sum(r['T1_closes_without_N_pl4'] for r in cp),
            'T1b_certificates_with_a_droppable_N_literal_rel_all_edges': sum(bool(r['T1b_droppable']) for r in cp),
            'T2_N_empty_closes_pl6': sum(r['T2_closes_without_N_pl6'] for r in cp),
            'T2_N_empty_closes_pl10': sum(r['T2_closes_without_N_pl10'] for r in cp),
            'T3_one_level_case_split_closes_every_case': len(t3),
            'T3_by_source': dict(t3_src),
            'T3_files': sorted(r['file'] for r in t3),
            'label': 'T1/T1b/T2: negative-search within the closure (power limits 4, 6, 10); T3: exact (see casesplit)',
        },
        'casesplit_certificates': {
            'cores': len(man),
            'new_case_certificates': sum(len(m['cases']) - 1 for m in man),
            'every_core_covers_all_2^k_cases': all(m['covers_all_2^k_cases'] for m in man),
            'check_coinc_py': rerun_cs,
            'independent_checker': {'ok': indc['ok'], 'failed': indc['failed']},
            'manifest': 'casesplit_manifest.json',
            'label': 'exact: these cores are unrealizable for EVERY configuration although their library '
                     'certificate needs 1-2 non-coincidences',
        },
        'singleton_probe_N_ge_2': {
            'certificates_tested': len(sp),
            'with_a_single_closing_non_coincidence': sum(bool(r['closing_singletons']) for r in sp),
            'label': 'negative-search within the closure (power limit 4, all archived edges, N = one cross pair)',
        },
        'deep_split_probe': {
            'tested': len(dp),
            'depth': (dp[0]['depth'] if dp else None),
            'unconditional_found': len(deep_unc),
            'by_source': dict(deep_src),
            'files': sorted(r['file'] for r in deep_unc),
            'label': 'exact when True (closure leaves whose hypotheses are the branch conditions); leaf '
                     'certificates not exported; partial if tested < 259',
        },
        'mutation_test': mut,
    }
    dman = json.load(open(os.path.join(HERE, 'deepsplit_manifest.json')))
    res['deepsplit_certificates'] = {
        'cores': [m['library_cert'] for m in dman if m['unconditional']],
        'leaf_certificates': sum(len(m['leaves']) for m in dman),
        'check_coinc_py': open(os.path.join(HERE, 'check_coinc_deepsplit.log')).read().strip().splitlines()[-1],
        'independent_checker': open(os.path.join(HERE, 'indep_check_deepsplit.log')).read().strip().splitlines()[-1],
        'tree': 'split on (3,1)~(4,2): non-coincident branch closes; coincident branch split on (1,0)~(3,1), both close',
        'manifest': 'deepsplit_manifest.json',
        'label': 'exact',
    }
    res['singleton_certificate'] = {
        'file': 'singleton_certs/A3main_0172_N1.json',
        'library_cert': 'A3main_0172.json (2 non-coincidences, 10 edges)',
        'new': '1 non-coincidence ((2,0),(3,0)) and 4 edges (a two-setting pole configuration that forces (2,0)~(3,0))',
        'check_coinc_py': open(os.path.join(HERE, 'check_coinc_singleton.log')).read().strip().splitlines()[-1],
        'independent_checker': open(os.path.join(HERE, 'indep_check_singleton.log')).read().strip().splitlines()[-1],
        'label': 'exact; shows the greedy N set is irredundant but not always of minimum size',
    }
    n_unc_extra = len(t3) + sum(1 for m in dman if m['unconditional'])
    res['corrected_counts'] = {
        'certified': 759,
        'certificates_without_N': 490,
        'cores_proven_unconditional_at_least': 490 + n_unc_extra,
        'A3main_unconditional_at_least': 28 + t3_src.get('A3main', 0) + sum(1 for m in dman if m['unconditional'] and m['library_cert'].startswith('A3main')),
        'A3coinc_unconditional': 419 + t3_src.get('A3coinc', 0),
        'nonmaxB8_unconditional_at_least': 15 + t3_src.get('nonmaxB8', 0),
        'A3main_still_needing_N_at_most': 256 - t3_src.get('A3main', 0) - sum(1 for m in dman if m['unconditional'] and m['library_cert'].startswith('A3main')),
        'note': 'one-level case split (10 cores) + depth-3 split (1 core); lower bounds, the split heuristics are not exhaustive',
    }
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(res['corrected_counts'], indent=1))
    print(json.dumps(res['closure_probes_on_the_269_certificates_with_N'], indent=1))
    print(json.dumps(res['singleton_probe_N_ge_2'], indent=1))
    print(json.dumps(res['deep_split_probe'], indent=1))


if __name__ == '__main__':
    main()
