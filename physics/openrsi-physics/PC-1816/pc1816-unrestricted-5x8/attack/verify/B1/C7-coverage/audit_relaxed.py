#!/usr/bin/env python3
"""Variant of audit_uncapped.py that ALSO relaxes the pre-stripping filter on cross-product
candidates in reduce_with_reference (engine: skip if deg(c1)+deg(c2) > max_deg+3, i.e. 11).
Here the bound is max_deg + EXTRA (env RELAX_EXTRA, default 8); the post-stripping
vertex-degree cap max_deg=8 and everything else are unchanged.  This is a (slightly)
larger family than the one claimed; it probes whether the pre-filter hid usable reductions.
usage: audit_relaxed.py CORE DISTINCT MAXD PFMAXD OUTJSON
"""
import inspect
import os
import sys
import textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
sys.path.insert(0, HERE)

if __name__ == '__main__':
    import exact_engine as E
    extra = int(os.environ.get('RELAX_EXTRA', '8'))
    src = textwrap.dedent(inspect.getsource(E.reduce_with_reference))
    assert src.count('max_deg + 3') == 1
    src = src.replace('max_deg + 3', f'max_deg + {extra}')
    src = src.replace('def reduce_with_reference(cl, ref, max_deg=8, max_res_deg=12):',
                      'def reduce_with_reference(cl, ref, max_deg=8, max_res_deg=60):')
    assert 'max_res_deg=60' in src
    ns = {}
    exec(compile(src, 'relaxed_reduce', 'exec'), E.__dict__, ns)
    E.reduce_with_reference = ns['reduce_with_reference']
    import audit_lp_status
    audit_lp_status.main()
