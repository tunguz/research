import json, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lazy_complete import brute_embeds, U
M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
fin = json.load(open('lazy_cond_B8.json'))['final']
G = U.edges_from_json(fin['full_edges'])
rng = random.Random(1)
P = 5
ok_pos = 0; ok_neg = 0; lz_agree = 0
cores = [U.edges_from_json(C) for C in st['cores']] + [U.edges_from_json(p['blocked']) for p in st['provisional']]
for t in range(40):
    C = rng.choice(cores)
    parts = sorted({w[0] for e in C for w in e})
    f = rng.sample(range(P), len(parts))
    sig = dict(zip(parts, f))
    pis = {x: rng.sample(range(3), 3) for x in parts}
    img = U.relabel_edges(C, sig, pis)
    # host graph: image plus some random extra edges
    allv = [(x, i) for x in range(P) for i in range(3)]
    extra = set()
    while len(extra) < 8:
        u, v = rng.sample(allv, 2)
        if u[0] != v[0]:
            extra.add((min(u, v), max(u, v)))
    H = U.canon_edges(list(img) + list(extra))
    b = brute_embeds(C, H, P)
    gadj, gdeg = U.graph_index(H)
    lz = U.LazyCore(C, 0).images(gadj, gdeg, cap=4)
    ok_pos += int(b); lz_agree += int(bool(lz) == b)
    # negative: remove one edge of the image from H unless another image remains (check with lazy)
    H2 = [e for e in H if e != img[0]]
    b2 = brute_embeds(C, H2, P)
    gadj2, gdeg2 = U.graph_index(H2)
    lz2 = U.LazyCore(C, 0).images(gadj2, gdeg2, cap=4)
    lz_agree += int(bool(lz2) == b2)
    ok_neg += int(not b2)
print(json.dumps({'positive_trials': 40, 'brute_found_planted_image': ok_pos,
                  'negative_trials_brute_false': ok_neg, 'brute_vs_LazyCore_agreement': f'{lz_agree}/80'}))
