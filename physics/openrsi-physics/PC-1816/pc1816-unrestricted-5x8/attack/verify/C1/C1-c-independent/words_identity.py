#!/usr/bin/env python3
"""Check that the hand-transcribed representative words in lb_indep.py are the
same as Astra's index words (0,0,0,0,0),(0,0,1,2,1),(0,1,1,2,2) read with the
documented ordering: bases = [axes] + [(s,t) in (-1,-1),(-1,1),(1,-1),(1,1)],
basis (s,t) = [ (1,2s,2t), (2,s,-2t), (2,-2s,t) ] (normalized rays)."""
import math, runpy, sys
HERE = sys.path[0]
sys.argv = ["lb_indep.py", HERE + "/logs/lb_indep_rerun_inside_words.json"]
ns = runpy.run_path(HERE + "/lb_indep.py", run_name="m")
nr, REPS = ns["nr"], ns["REPS"]
axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
order = [axes] + [[nr((1, 2*s, 2*t)), nr((2, s, -2*t)), nr((2, -2*s, t))] for s in (-1, 1) for t in (-1, 1)]
idx_words = [((0, 0, 0, 0, 0), 2), ((0, 0, 1, 2, 1), 1), ((0, 1, 1, 2, 2), 1)]
ok = all(frozenset(order[b][j] for b, j in enumerate(ix)) == w0 and wt == wt0
         for (ix, wt), (w0, wt0) in zip(idx_words, REPS))
print("representative words identical to Astra's index words:", ok)
assert ok
