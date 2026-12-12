"""Labelled FLOAT sanity check of the special-line count (independent of the exact code):
build the 57 rays numerically from sixth roots, take bilinear cross products of all pairs,
canonicalize (unit norm, first |coord|>1e-9 made real positive), cluster with tolerance 1e-8."""
import itertools, json, numpy as np
w = np.exp(1j*np.pi/3)
alph = [0] + [w**k for k in range(6)]
rays = []
def canon(v):
    v = np.asarray(v, complex); v = v/np.linalg.norm(v)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    return v*np.conj(v[k])/abs(v[k])
def key(v): return tuple(np.round(np.concatenate([v.real, v.imag]), 7))
seen = {}
for v in itertools.product(alph, repeat=3):
    if all(abs(c) < 1e-12 for c in v): continue
    c = canon(v); seen.setdefault(key(c), c)
rays = list(seen.values())
lines = {}
for a, b in itertools.combinations(rays, 2):
    c = canon(np.cross(a, b)); lines.setdefault(key(c), c)
lib = set(seen.keys())
herm = {key(canon(np.conj(c))) for c in lines.values()}
out = {"rays": len(rays), "distinct_bilinear_lines": len(lines), "library_among_them": len(lib & set(lines)),
       "distinct_hermitian_lines": len(herm), "library_among_hermitian": len(lib & herm)}
print(json.dumps(out)); json.dump(out, open("logs/float_lines_sanity.json", "w"))
