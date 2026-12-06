#!/usr/bin/env python3
"""Score a realized configuration with the any-POVM machinery of ../search.

Conventions.  Alice's measurement vectors phi (columns of U[x]); Schmidt
coefficients lambda = sqrt(g / sum g).  In ../search, Alice rays are
a = conj(phi) (orthonormal bases) and Bob's rank-one vectors b resolve
G = diag(g) (any scale); a pair has probability zero iff <a, b> = 0.
column_generation returns a lower bound on the fractional number of Bob
settings over ALL Bob POVMs at this state (its seed columns are only
optimistic at G != I, which keeps the bound valid).
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'search'))


def alice_rays(U):
    return [[np.conj(U[x][:, i]) for i in range(3)] for x in range(len(U))]


def fractional_cover(U, g, node_limit=300_000, verbose=False):
    import warnings
    warnings.filterwarnings('ignore')
    import povm_check as PC
    G = np.diag(np.asarray(g, float))
    tstar, done = PC.column_generation(alice_rays(U), G=G, verbose=verbose, node_limit=node_limit)
    return tstar, done
