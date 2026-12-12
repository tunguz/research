#!/usr/bin/env python3
"""C5-logic (round 2) audit of the five exact-only CEGAR runs of track B2 (main + 4 replicates).

Read-only on track B2's files.  For every run (state.json + certificate dir):
  * result / provisional / realizable / log bookkeeping (one SAT candidate per exact core, no
    checker failure, no numerics, no fallback branch);
  * every log entry went through the FIRST branch of find_exact (comb(S, False) on the whole
    minimized candidate S succeeded) -> attempts == [('combinatorial filter on candidate', |C|, t)];
  * core C_k is a subset of candidate S_k; S_k contains every pair required by its Bob groups,
    has <= B groups and covers all 3^P words (cegar.covers, the archived model semantics);
  * loop consistency: no relabelled image of an earlier core C_j (j < k) is contained in S_k
    (S_k is a subset of a SAT model of the formula that already blocked those images);
  * re-run: B1's exact_engine.certify_combinatorial(P, S_k, distinct_rays=False) on the WHOLE
    candidate, and the resulting certificate is checked by B2's independent checker (with the
    candidate as the core) -- this re-derives the claim "the combinatorial closure refuted the
    whole minimized candidate" independently of the logs;
  * both standalone checkers (B1 check_certificate with core matching, B2 check) on every stored
    certificate, plus: stored certificate edges == stored core, assumptions.distinct_rays false,
    source.core_index == k, source.tag == state tag.
Writes r2_state_audit.json next to this file.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, B2)
import b2util as U  # noqa: E402  (sets sys.path for nonmax/ and certify/)


def my_images(core, P):
    """All relabellings (settings permutation x outcome permutations), own implementation."""
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            img = []
            for u, v in core:
                a = (sig[u[0]], pis[u[0]][u[1]])
                b = (sig[v[0]], pis[v[0]][v[1]])
                img.append((a, b) if a < b else (b, a))
            out.add(frozenset(img))
    return out


def audit_run(name, state_path, cert_dir, expect_solver, expect_seed):
    import cegar as CG
    import exact_engine as E
    import check_certificates as CK
    import check_comb_independent as CI
    st = json.load(open(state_path))
    P, B, tag = st['P'], st['B'], st['tag']
    prob = []
    rec = {'run': name, 'solver': st.get('solver', '(absent)'), 'phase_seed': st.get('phase_seed', '(absent)'),
           'result': st['result'], 'cores': len(st['cores']), 'log_entries': len(st['log']),
           'provisional': len(st['provisional']), 'realizable': len(st['realizable'])}
    if expect_solver is not None and st.get('solver') != expect_solver:
        prob.append(f'solver {st.get("solver")} != {expect_solver}')
    if expect_seed != 'skip' and st.get('phase_seed') != expect_seed:
        prob.append(f'phase_seed {st.get("phase_seed")} != {expect_seed}')
    if st['result'] != 'UNSAT':
        prob.append('result not UNSAT')
    if st['provisional'] or st['realizable']:
        prob.append('provisional/realizable entries present')
    if not (len(st['cores']) == len(st['core_info']) == len(st['log'])):
        prob.append('cores/core_info/log length mismatch')
    cert_files = sorted(f for f in os.listdir(cert_dir) if f.endswith('.json'))
    if len(cert_files) != len(st['cores']):
        prob.append(f'{len(cert_files)} certificate files for {len(st["cores"])} cores')
    images_by_core = []
    whole_ok = 0
    whole_sizes = []
    stored_ok_b1 = stored_ok_b2 = 0
    subset_viol = 0
    t0 = time.time()
    for k, entry in enumerate(st['log']):
        C = U.edges_from_json(st['cores'][k])
        S = U.edges_from_json(entry['candidate'])
        info = st['core_info'][k]
        groups = [[tuple(w) for w in g] for g in entry['groups']]
        if entry.get('it') != k:
            prob.append(f'entry {k}: it={entry.get("it")}')
        if entry.get('result') != f'exact core {k}':
            prob.append(f'entry {k}: result {entry.get("result")}')
        if 'checker_failure' in entry or 'numerics' in entry:
            prob.append(f'entry {k}: checker_failure/numerics present')
        att = entry.get('attempts')
        if not (len(att) == 1 and att[0][0] == 'combinatorial filter on candidate' and att[0][1] == len(C)):
            prob.append(f'entry {k}: attempts {att}')
        if info.get('how') != 'combinatorial deletion filter on the candidate' or info.get('method') != 'combinatorial' \
                or info.get('distinct_rays') or info.get('iteration') != k or info.get('edges') != len(C):
            prob.append(f'entry {k}: core_info {info}')
        if not set(C) <= set(S):
            prob.append(f'entry {k}: core not a subset of candidate')
        if entry.get('candidate_edges') != len(S):
            prob.append(f'entry {k}: candidate_edges mismatch')
        if len(groups) > B:
            prob.append(f'entry {k}: {len(groups)} groups > B')
        req = {CG.canon((u, v)) for g in groups for u, v in itertools.combinations(g, 2)}
        if not req <= set(S):
            prob.append(f'entry {k}: a group pair is missing from the candidate')
        if not CG.covers(S, groups, P):
            prob.append(f'entry {k}: candidate does not cover')
        # loop consistency: earlier cores' images must not be inside this candidate
        Sset = frozenset(S)
        for j in range(k):
            if any(img <= Sset for img in images_by_core[j]):
                subset_viol += 1
                prob.append(f'entry {k}: contains an image of earlier core {j}')
                break
        images_by_core.append(my_images(C, P))
        # whole-candidate combinatorial refutation, re-derived and independently checked
        cert_S, _ = E.certify_combinatorial(P, S, False)
        if cert_S is None:
            prob.append(f'entry {k}: certify_combinatorial(candidate) returned None')
        else:
            try:
                n = CI.check(cert_S, {frozenset(e) for e in S}, P)
                whole_ok += 1
                whole_sizes.append(n)
            except Exception as ex:          # noqa: BLE001
                prob.append(f'entry {k}: whole-candidate certificate rejected by B2 checker: {ex}')
        # stored certificate
        cert = json.load(open(os.path.join(cert_dir, info['cert_file'])))
        if cert.get('source', {}).get('core_index') != k or cert.get('source', {}).get('tag') != tag:
            prob.append(f'entry {k}: certificate source {cert.get("source")}')
        if cert['assumptions'].get('distinct_rays'):
            prob.append(f'entry {k}: stored certificate assumes distinct rays')
        if U.edges_from_json(cert['edges']) != C:
            prob.append(f'entry {k}: stored certificate edges differ from core')
        try:
            CK.check_certificate(cert, {tag: st['cores']})
            stored_ok_b1 += 1
        except Exception as ex:              # noqa: BLE001
            prob.append(f'entry {k}: B1 checker: {ex}')
        try:
            CI.check(cert, {frozenset(e) for e in C}, P)
            stored_ok_b2 += 1
        except Exception as ex:              # noqa: BLE001
            prob.append(f'entry {k}: B2 checker: {ex}')
    rec.update({'whole_candidate_refuted_and_checked': whole_ok, 'stored_certs_ok_B1': stored_ok_b1,
                'stored_certs_ok_B2': stored_ok_b2, 'earlier_core_image_in_candidate': subset_viol,
                'core_sizes': [len(c) for c in st['cores']],
                'core_settings': [U.nparts(U.edges_from_json(c)) for c in st['cores']],
                'image_counts_logged': [ci['images_blocked'] for ci in st['core_info']],
                'image_counts_recomputed': [len(x) for x in images_by_core],
                'seconds': round(time.time() - t0, 1), 'problems': prob})
    if rec['image_counts_logged'] != rec['image_counts_recomputed']:
        prob.append('logged image counts differ from recomputed orbit sizes')
    return rec


def main():
    runs = [('main', os.path.join(B2, 'state_fresh.json'), os.path.join(B2, 'certificates'), None, 'skip')]
    for nm, sv, sd in (('rep_glucose4_snone', 'glucose4', None), ('rep_cadical195_s1', 'cadical195', 1),
                       ('rep_maplechrono_s2', 'maplechrono', 2), ('rep_minisat22_s3', 'minisat22', 3)):
        d = os.path.join(B2, 'runs', nm)
        runs.append((nm, os.path.join(d, 'state.json'), os.path.join(d, 'certificates'), sv, sd))
    out = []
    for r in runs:
        rec = audit_run(*r)
        out.append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k not in ('core_sizes', 'core_settings',
                          'image_counts_logged', 'image_counts_recomputed')}), flush=True)
    tot = {'total_candidates': sum(r['log_entries'] for r in out),
           'total_whole_candidate_refuted': sum(r['whole_candidate_refuted_and_checked'] for r in out),
           'replicate_cores': sum(r['cores'] for r in out[1:]),
           'replicate_certs_ok_B1': sum(r['stored_certs_ok_B1'] for r in out[1:]),
           'replicate_certs_ok_B2': sum(r['stored_certs_ok_B2'] for r in out[1:]),
           'problems': sum(len(r['problems']) for r in out)}
    print(json.dumps(tot), flush=True)
    with open(os.path.join(HERE, 'r2_state_audit.json'), 'w') as f:
        json.dump({'runs': out, 'totals': tot}, f, indent=1)


if __name__ == '__main__':
    main()
