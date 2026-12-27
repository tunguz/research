"""Demonstrate, but do not count as passes, two out-of-contract hazards."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

import numpy as np

from gauss import ball
from supplements.audit import mass, cuts, contour

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral-independent'))
import temporal


def examples():
    x = np.array([[-(1<<63)], [1]],dtype=np.int64)
    peak = ball(temporal.peak(x))
    truth = Q(1<<63,temporal.S)
    expected = 1+(1<<63)
    actual = int(temporal.difference(x,1)[0,0])
    q = Q(-1,4)
    outputs = {'check_mass.printed':mass.printed(q,8),'check_cuts.outward':cuts.outward(q),
               'contour.decimal':contour.decimal(q)}
    return dict(status='OUT_OF_CONTRACT_EXAMPLES',
                temporal=dict(peak_bounds=list(map(str,peak)),exact=str(truth),miss=peak[1]<truth,
                              first_difference=actual,expected=expected),
                decimal=dict(input=str(q),outputs=outputs,
                             too_low_for_upper=[k for k,v in outputs.items() if Q(v)<q]))


if __name__=='__main__':
    print(json.dumps(examples(),indent=2,sort_keys=True))
