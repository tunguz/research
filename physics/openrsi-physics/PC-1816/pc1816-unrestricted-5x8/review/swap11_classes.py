#!/usr/bin/env python3
"""Eleven-basis fixed party: Cabello's nine plus two more E57 bases, against four arbitrary POVMs at G = I.
The symmetry group of the nine (order 432, swap_orbits.py) is transitive on the twelve Fourier-type bases, so every
pair of extra bases is equivalent to one containing basis 10, and every standard+Fourier pair to {0, 10}.  The 78
pairs form four classes; this runs the 12 representatives {0,10} and {10,b}, b = 11..21 (several per class).
Usage: swap11_classes.py [PROCS]      Output: results/swap11_classes.jsonl.   Slow: 4-40+ minutes per configuration.
NUMERICAL."""
import common
import sys

import swap_supersets

if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    jobs = [tuple(common.NINE + [0, 10])] + [tuple(common.NINE + [10, b]) for b in range(11, 22)]
    swap_supersets.run(jobs, procs, 'swap11_classes.jsonl')
