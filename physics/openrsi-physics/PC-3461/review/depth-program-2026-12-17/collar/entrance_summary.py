"""Summarize the floating-point entrance files entr_K*_b.json into a small table (README section 2).
Usage: python entrance_summary.py SCRATCHDIR > entrance_summary.txt"""
import sys, json, glob, numpy as np
from fcore import constants
d=sys.argv[1]
print('K      sign  points  max|dx|/|dl|  max|dxi|/|dl|  max|dphi|/|dl|  min d1     n1(max)  t0 range     eps at n1')
for K in (0.0001,0.01,0.02,0.03,0.034):
    for b in '+-':
        r=[x for x in json.load(open(f'{d}/entr_K{K}_{b}.json')) if x.get('ok')]
        m,g,o=constants(K); n1=max(x['n1'] for x in r if x['n1'] is not None)
        print(f"{K:<7g}{b:^5}{len(r):^8d}{max(x['rx'] for x in r):^14.3g}{max(x['rxi'] for x in r):^15.3g}{max(x['rphi'] for x in r):^16.3g}"
              f"{min(x['d1'] for x in r):<11.2e}{n1:^9d}[{min(x['t0'] for x in r):.1f},{max(x['t0'] for x in r):.1f}]  {np.exp(-(n1+1)*np.pi*g/o):.1e}")
