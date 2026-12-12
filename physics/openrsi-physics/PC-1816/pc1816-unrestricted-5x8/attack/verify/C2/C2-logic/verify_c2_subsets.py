#!/usr/bin/env python3
"""Monotonicity consistency check for claim C2 (audit).

If a six-basis configuration has an unexcludable 6-word, every 5-subword is
unexcludable too (an excluding POVM for the 5-word would exclude the 6-word),
so every 5-subconfiguration is dead.  Hence no 5-subconfiguration of a
certified-dead six-basis configuration may be (up to the symmetry group) a
configuration that is reported ALIVE (has a finite realizable projective
cover, e.g. the Cabello-type orbit [0,10,13,18,21]) or that has a converged
finite fractional-cover value over genuine POVM columns.

Also reports which of the 5 E57 five-basis orbits that were NOT certified
dead (bounds 9.5-16 in SUMMARY_C2) are implied dead by a six-basis
certificate, and checks that the implied word is indeed certified by the
same H (H restricted to fewer rays stays valid) -- re-verified exactly.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_c2_exact as V        # noqa: E402
import verify_c2_orbits as O       # noqa: E402


def main():
    K, rays, bases = V.exact_library('e57')
    perms = O.group_perms('e57', K, rays, bases)
    def canon(c):
        return min(O.orbit(tuple(c), perms))
    six = json.load(open(os.path.join(V.SURV, 'exact_dead_words.json')))
    recs = [json.loads(l) for l in open(os.path.join(V.SURV, 'exact_dead5.jsonl')) if l.strip()]
    dead5 = {tuple(r['idx']) for r in recs if r['lib'] == 'e57'}
    orb = json.load(open(os.path.join(V.ROOT, 'search', 'results', 'orbits_e57.json')))
    near = {tuple(t[0]): (t[1], t[2]) for t in orb['near']}
    good = {tuple(g[1]) for g in orb['good']}
    not_cert = [(0, 1, 10, 12, 14), (0, 10, 11, 12, 13), (0, 10, 11, 12, 14), (0, 10, 11, 12, 16), (1, 10, 13, 16, 19)]
    implied = {}
    contradictions = []
    for e in six:
        idx = e['idx']; word = e['certified_word']['word']; Hs = e['certified_word']['certificate']['H']
        for drop in range(6):
            sub = [b for k, b in enumerate(idx) if k != drop]
            subw = [w for k, w in enumerate(word) if k != drop]
            c = canon(sub)
            r = V.check_record('e57', K, rays, bases, sub, subw, Hs, e['certified_word']['certificate']['trace'])
            assert r['ok'], (idx, drop)
            implied.setdefault(c, []).append((tuple(idx), drop))
            if c in good:
                contradictions.append({'six': idx, 'sub': sub, 'canon': c, 'why': 'listed as good (finite projective cover)'})
    status = {}
    for c in implied:
        status[str(list(c))] = ('dead5-certified' if c in dead5 else
                                'near-miss (implied dead by six-basis certificate)' if c in near else
                                'NOT-CERTIFIED-BOUNDED' if c in set(not_cert) else 'other')
    out = {'implied_dead_five_orbits': len(implied),
           'status': status,
           'contradictions_with_good': contradictions,
           'not_certified_but_implied_dead': [list(c) for c in not_cert if c in implied],
           'near_miss_implied_dead': {str(list(c)): near[c] for c in implied if c in near}}
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'verify_c2_subsets_result.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
