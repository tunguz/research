#!/usr/bin/env python3
"""Sanity checks (verifier C3): (1) every provisional core is a subset of its candidate; count whole-candidate
blocks and settings of the active ones; (2) my embedder finds each core inside its own candidate, and finds
images of relabelled copies (random relabelling of the candidate)."""
import json, os, random, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sat_recheck import images_in_graph, core_edges, canon, TRACK, OUT
st = json.load(open(os.path.join(TRACK, 'state_5x8_final.json')))
rng = random.Random(7)
res = {'subset_ok': 0, 'whole_candidate_active': 0, 'whole_candidate_all': 0, 'found_in_candidate': 0,
       'found_in_relabelled_candidate': 0, 'n': 0}
bysettings = collections.Counter()
for k, pr in enumerate(st['provisional']):
    C = core_edges(pr['blocked']); G = core_edges(pr['candidate'])
    res['n'] += 1
    res['subset_ok'] += set(C) <= set(G)
    whole = set(C) == set(G)
    res['whole_candidate_all'] += whole
    if pr.get('superseded_by_exact') is None:
        res['whole_candidate_active'] += whole
        bysettings[len({w[0] for e in C for w in e})] += 1
    res['found_in_candidate'] += len(images_in_graph(C, set(G))) > 0
    sig = list(range(5)); rng.shuffle(sig)
    pis = [rng.sample(range(3), 3) for _ in range(5)]
    G2 = {canon((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in G}
    res['found_in_relabelled_candidate'] += len(images_in_graph(C, G2)) > 0
res['active_by_settings'] = dict(bysettings)
# exact cores: subset of some provisional core?
res['exact_equal_to_superseded_prov'] = sum(1 for C in st['cores'] if any(set(core_edges(C)) <= set(core_edges(p['blocked'])) for p in st['provisional'] if p.get('superseded_by_exact') is not None))
print(json.dumps(res))
json.dump(res, open(os.path.join(OUT, 'embed_sanity.json'), 'w'), indent=1)
