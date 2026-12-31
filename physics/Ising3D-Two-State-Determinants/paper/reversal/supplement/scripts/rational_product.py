"""Check the residual certificate in characteristic zero by integer products only.

The predictors L_n are regenerated from the order-16 walks. No linear algebra
or selection of pivot columns is used here.
"""
import hashlib
import lzma
from pathlib import Path

from scripts.archive import check_digest
from scripts.onsager_reversal_three_residual import equations, terms
from scripts.pressure import target


def verify():
    name = "rational.txt"
    data = lzma.decompress((Path(__file__).resolve().parents[1] / "certificates" / (name + ".xz")).read_bytes())
    check_digest(name, hashlib.sha256(data).hexdigest())
    records = data.decode("ascii").splitlines()
    den = int(records[0])
    if den <= 0 or den.bit_length() != 4476:
        raise ArithmeticError("bad denominator")
    L = equations()
    z = target()
    A = {n: terms(L[n], n // 2) for n in range(4, 17, 2)}
    polys = {}
    for n in range(6, 17, 2):
        g = A[n].copy()
        for m, a in A[4].items():
            key = (*m[:4], m[4] + n // 2 - 2)
            g[key] = g.get(key, 0) - z[n // 2 - 2] * a
        polys[n] = g
    total = {m: -den * c for m, c in terms(L[4] ** 6, 12).items()}
    used = set()
    for record in records[1:]:
        n, *m, c = map(int, record.split())
        if n not in polys or len(m) != 5 or min(m) < 0 or sum(m) != 12 - n // 2:
            raise ArithmeticError("bad cofactor monomial")
        key = (n, *m)
        if not c or key in used:
            raise ArithmeticError("bad cofactor term")
        used.add(key)
        for t, a in polys[n].items():
            k = tuple(x + y for x, y in zip(t, m))
            total[k] = total.get(k, 0) + a * c
    if not used or any(total.values()):
        raise ArithmeticError("rational product disagrees with target")
    print(f"Integer product verified for {len(used)} nonzero rational cofactor terms")


if __name__ == "__main__":
    verify()
