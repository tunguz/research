"""Exact fifth-effect and old-axis certificate replay for the (5, 6, 10) spectrum."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys

from trace import DOT_SCALE, upper_dot

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'disks'))
from fifth import check as check_fifth

# Consecutive cut values for beta, measured in units of 1/10000.
CUTS = (1750,2000,2250,2420)


def trace_contradiction(h, lo, hi):
    n, t = h[:3], h[3]
    dot = upper_dot(n,lo,hi)
    a = 272*DOT_SCALE*t - 68*dot
    b = (102**2+170**2)*DOT_SCALE*t - (170**2-102**2)*dot
    rhs = 85*102*170 * DOT_SCALE**2 * (sum(x*x for x in n)-t*t)
    return min(a,b)>0 and a*b>rhs


def replay(binary, lo_tick, hi_tick):
    lo, hi = Fraction(lo_tick,10000), Fraction(hi_tick,10000)
    path = HERE/f'cover_{lo_tick}_{hi_tick}.json.gz'
    with gzip.open(path,'rt') as source:
        archive = json.load(source)
    messages = [str(len(archive))]
    for i,entry in enumerate(archive):
        is_trace = set(entry)=={'trace'}
        if not is_trace and set(entry) not in ({'H'},{'H','dual'}):
            raise ValueError(f'invalid certificate keys at {i}')
        forms = [entry['trace']] if is_trace else entry['H']
        for h in forms:
            if (len(h)!=4 or any(type(x) is not int for x in h) or not 0<=h[3]<=h[2]
                    or sum(x*x for x in h[:3])<=h[3]**2):
                raise ValueError(f'invalid indefinite form {i}')
        passed = trace_contradiction(forms[0],lo,hi) if is_trace else check_fifth(entry,lo,hi)
        if not passed:
            raise ArithmeticError(f'failure in {path.name} at certificate {i}')
        messages.append(str(len(forms))+' '+' '.join(str(x) for h in forms for x in h))
    run = subprocess.run([str(binary)],input='\n'.join(messages)+'\n',text=True,
                         stdout=subprocess.PIPE,check=True)
    print(f'PASS [{lo},{hi}], {len(archive)} certificates, {run.stdout.strip()}',flush=True)


def main():
    with TemporaryDirectory() as folder:
        binary = Path(folder)/'cover'
        subprocess.run(['c++','-std=c++17','-O2',str(HERE/'cover.cpp'),'-o',str(binary)],check=True)
        for lo,hi in zip(CUTS,CUTS[1:]):
            replay(binary,lo,hi)


if __name__=='__main__':
    main()
