"""Shared setup for the review probes (2026-12-07).  Everything in this folder is NUMERICAL.

The probes reuse two engines of the project:
  search/povm_check.py        column generation and SDP cone tests at G = I (round zero)
  round2/anystate/core.py     track N's SOCP for W;  round2/anystate/fastcg.py  its fast column generation
Run them with a Python that has NumPy, SciPy, CVXPY and Clarabel (see ../HANDOFF.md, section 4).
"""
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(HERE, 'results')
os.makedirs(RES, exist_ok=True)
for _p in (os.path.join(ROOT, 'search'), os.path.join(ROOT, 'round2', 'anystate'), HERE):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# E57 library indices (search/library_sweep.py order)
STD = 0                       # the standard basis
NINE = list(range(1, 10))     # Cabello's nine Bob bases {e_k, e_i + p e_j, e_i - p e_j}, p in {1, w, w^2}
FOURIER = list(range(10, 22)) # the twelve bases with all entries of modulus 1 (Cabello's five = 0,10,13,18,21)
CABELLO5 = (0, 10, 13, 18, 21)
MUB4 = (0, 10, 12, 14)


def check_nine():
    """Assert that NINE really is the set of bases with one axis ray and two two-coordinate rays."""
    import core
    rays, bases = core.library('e57')

    def wt(r):
        return sum(1 for z in r if abs(z) > 1e-12)
    found = [b for b, tr in enumerate(bases) if sorted(wt(rays[i]) for i in tr) == [1, 2, 2]]
    assert found == NINE, found
    return found


def popcount(x):
    return bin(x).count('1')
