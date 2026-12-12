"""Check that the 'bases' field of the E1 certificates equals E57 library bases
[10,11,12,14,16,19] (library_sweep.init('e57')), ray by ray up to phase, and
whether it equals the conjugate configuration. Read-only use of ROOT/search."""
import json, sys, os
import numpy as np
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS
LS.init('e57')
print('library rays', len(LS.RAYS), 'bases', len(LS.BASES))
E1 = os.path.join(ROOT, 'round2/e57/unresolved')
zeta = np.exp(1j*np.pi/3)
out = {}
for f in ['cert_P435.json', 'cert_W.json', 'cert_member.json']:
    d = json.load(open(os.path.join(E1, f)))
    assert d['basis_library_indices'] == [10, 11, 12, 14, 16, 19]
    certrays = [np.array([zeta**k for k in r])/np.sqrt(3) for B in d['bases'] for r in B]
    librays = [np.array(LS.RAYS[i], dtype=complex) for b in [10,11,12,14,16,19] for i in LS.BASES[b]]
    librays = [v/np.linalg.norm(v) for v in librays]
    def same(u, v):
        return abs(abs(np.vdot(u, v)) - 1) < 1e-12
    eq_order = all(same(certrays[i], librays[i]) for i in range(18))
    # same per basis up to outcome order
    eq_set = all(all(any(same(certrays[3*x+o], librays[3*x+p]) for p in range(3)) for o in range(3)) for x in range(6))
    eq_conj_set = all(all(any(same(np.conj(certrays[3*x+o]), librays[3*x+p]) for p in range(3)) for o in range(3)) for x in range(6))
    print(f, 'equal in order:', eq_order, ' equal per basis up to outcome order:', eq_set, ' conj equal:', eq_conj_set)
    out[f] = {'equal_in_order': bool(eq_order), 'equal_per_basis': bool(eq_set), 'conj_equal_per_basis': bool(eq_conj_set)}
for b in [10,11,12,14,16,19]:
    print(b, [np.round(np.angle(np.array(LS.RAYS[i], dtype=complex)/LS.RAYS[i][0])/(np.pi/3)).astype(int).tolist() if abs(LS.RAYS[i][0])>1e-9 else LS.RAYS[i] for i in LS.BASES[b]])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_bases.json'), 'w'), indent=1)
