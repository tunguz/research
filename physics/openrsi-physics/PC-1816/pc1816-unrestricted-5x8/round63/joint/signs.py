"""Exact phase tests for the joint amplitude table. No angles or tolerances."""
from itertools import combinations

I = range(16)
GROUPS = [range(i, i+4) for i in range(0,16,4)]


def restrictions(rows):
    # A phase is measured in half turns, modulo 2.
    for flip in (False,True):
        def cell(i,j):
            return (j,i) if flip else (i,j)

        for i,k in combinations(I,2):
            sets = []
            for group in GROUPS:
                common = []
                for j in group:
                    vals = [rows[r][c] for r,c in [cell(i,j),cell(k,j)]]
                    if '0' in vals:
                        continue
                    if '?' in vals:
                        break  # this intersection is not determined
                    common.append(j)
                else:
                    sets.append(tuple(common))
            singles = [v[0] for v in sets if len(v)==1]
            if () in sets and singles:
                yield {},1
                continue
            def cross(a,b):
                return {cell(i,a):1,cell(k,a):-1,cell(k,b):1,cell(i,b):-1}
            for a,b in combinations(singles,2):
                yield cross(a,b),0
            if () in sets:
                for v in sets:
                    if len(v)==2:
                        yield cross(*v),1


def phase_conflict(rows):
    """Integer elimination in R/(2Z). Return the inconsistent prefix or None."""
    basis = {}
    for number,(row,sign) in enumerate(restrictions(rows),1):
        while row:
            i = min(row)
            if row[i]<0:
                row = {k:-v for k,v in row.items()}
            if i not in basis:
                basis[i] = row,sign
                break
            prev,bit = basis[i]
            if row[i]<prev[i]:
                basis[i] = row,sign
                row,sign,prev,bit = prev,bit,row,sign
            q = row[i]//prev[i]
            for k,v in prev.items():
                row[k] = row.get(k,0) - q*v
                if not row[k]:
                    del row[k]
            sign ^= (q & 1)*bit
        else:
            if sign:
                return number
    return None
