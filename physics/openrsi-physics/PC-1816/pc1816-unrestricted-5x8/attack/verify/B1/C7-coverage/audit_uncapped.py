#!/usr/bin/env python3
"""Same as audit_lp_status.py, but reduce_with_reference keeps residuals whose PRE-stripping
predicted degree exceeds 12 (max_res_deg=60).  The LP still only uses residuals of true
degree <= D, so this is exactly the stated family 'degree-D LP Positivstellensatz over the
engine's reductions' without the predicted-degree filter.
usage: audit_uncapped.py CORE DISTINCT MAXD PFMAXD OUTJSON
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
sys.path.insert(0, HERE)

if __name__ == '__main__':
    import exact_engine as E
    _orig = E.reduce_with_reference

    def reduce_uncapped(cl, ref, **kw):
        kw['max_res_deg'] = 60
        return _orig(cl, ref, **kw)
    E.reduce_with_reference = reduce_uncapped
    import audit_lp_status
    audit_lp_status.main()
