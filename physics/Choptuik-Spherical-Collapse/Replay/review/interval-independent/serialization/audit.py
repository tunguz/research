"""Check retained Stage 4 binary64 transport, outward conversion and text formats."""
from fractions import Fraction as Q
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parents[1]
FLOW = REVIEW/'escape-independent/flow'
CROSS = REVIEW/'escape-independent/trapping'
TRAP = REVIEW/'trapping-independent'
NEG = REVIEW/'negative-independent'
sys.path[:0] = list(map(str, (NEG, TRAP, CROSS, FLOW)))
import collect
import derive
import proof
import run
import solve

if not __debug__ or sys.byteorder != 'little':
    raise SystemExit('Use Python without -O on a little-endian host')


def exact(x):
    """Decode a finite binary64 word by splitting its sign, exponent and fraction."""
    word, = struct.unpack('<Q', struct.pack('<d', x))
    e = (word >> 52) & 2047
    assert e != 2047
    n = (word & (2**52-1)) + (2**52 if e else 0)
    return (-n if word >> 63 else n) * Q(2)**(max(e,1)-1075)


def neighbors(q):
    """Exact floor, ties-to-even nearest and ceiling, restricted to finite results."""
    if not q:
        return (Q(0),)*3
    k = abs(q.numerator).bit_length()-q.denominator.bit_length()
    k -= int(abs(q) < Q(2)**k)
    delta = Q(2)**(max(k,-1022)-52)
    lo, r = divmod(q, delta)
    hi = lo + int(r != 0)
    near = hi if 2*r>delta or (2*r==delta and lo%2) else lo
    return lo*delta, near*delta, hi*delta


def hexadecimal(token):
    signed, power = token.lower().split('p')
    before, _, after = signed.lstrip('-').partition('.')
    v = int(before+after,16) * Q(2)**(int(power)-4*len(after))
    return -v if signed.startswith('-') else v


def conversions(words):
    cases = [Q(0), Q(1,2000), Q(1,2500), Q('1e-11'), Q('3.63e-14')]
    for power in (-1074,-1022,-640,-160,-104,-53,-1,0,1,52,100,1023):
        for j in (-1,1,3,7):
            cases.append(Q(2)**power * (1+Q(j,2**53)))
    cases += [Q(1,2**1075), Q(3,2**1075), Q(2**53-1)*2**971]
    cases += [Q(x) for arr in json.loads((FLOW/'launches.json').read_bytes()).values() for x in arr]
    cases += [-q for q in cases if q]
    for q in cases:
        lo, near, hi = neighbors(q)
        for bracket in (proof.ordered, derive.raw.bracket):
            pair = bracket(q.numerator, q.denominator)
            assert tuple(map(exact,pair)) == (lo,hi)
            words.extend(pair)
        if q >= 0:
            assert exact(solve.ceiling(q)) == exact(run.up(q)) == hi
            assert exact(struct.unpack('<d',run.pack([q]))[0]) == hi
        x = float(q)
        assert exact(x) == near
        assert Q(solve.textup(x)) == near
        assert collect.rnd(x,True) == math.floor(near*10**12)
        assert collect.rnd(x) == math.ceil(near*10**12)
    for steps in (1,2,4,8,16):
        a,b = Q(3,500), Q(1,500)
        out = solve.times([a,a],[b,b],steps)
        for i in range(steps):
            for j,q in enumerate((a+i*b/steps,a+(i+1)*b/steps,b/steps)):
                l,_,u = neighbors(q)
                pos = 6*i+2*j
                assert list(map(exact,out[pos:pos+2])) == [l,u]
    return len(cases)


def audit_short(raw,words):
    counts = dict(tokens=0, decimal_below=0, decimal_above=0)
    def check(s):
        q = Q(s)
        x = float(s)
        val = exact(x)
        l,m,h = neighbors(q)
        assert m == val == Q(x)
        assert tuple(map(exact,derive.raw.bracket(q.numerator,q.denominator))) == (l,h)
        assert exact(json.loads(json.dumps(x))) == val
        counts['tokens'] += 1
        counts['decimal_below'] += int(q < val)
        counts['decimal_above'] += int(q > val)
        words.append(x)
        return x
    data = json.loads(raw, parse_float=check)
    assert data == json.loads(raw)
    # A shortest decimal can move an endpoint inward in either direction.
    assert counts['decimal_below'] and counts['decimal_above']
    return counts


def audit_cut(raw,words):
    cells = 0
    def walk(v):
        nonlocal cells
        if isinstance(v,list):
            for item in v:
                walk(item)
        else:
            assert isinstance(v,str)
            q = Q(v)
            x = float(q)
            assert q == exact(x) == Q(solve.textup(x))
            words.append(x)
            cells += 1
    for k,v in json.loads(raw).items():
        if k not in ('subdivisions','radius','d'):  # integer or analytic rational parameters
            walk(v)
    return cells


def audit_hex(raw,words):
    count = 0
    for line in gzip.decompress(raw).splitlines():
        vals = json.loads(line)['values']
        read = derive.parse(vals)
        for name,s in zip(derive.KEYS[3:], vals[3:], strict=True):
            val = hexadecimal(s)
            x = float.fromhex(s)
            assert val == exact(x) == read[name]
            words.append(x)
            count += 1
    return count


def native(words):
    with tempfile.TemporaryDirectory() as d:
        app = Path(d)/'print'
        subprocess.run([os.getenv('CXX','clang++'),'-std=c++20','-O3',
                        HERE/'print.cpp','-o',app],check=True)
        result = subprocess.run([app], input=struct.pack('<%dd'%len(words),*words),
                                stdout=subprocess.PIPE,check=True)
    for src,line in zip(words,result.stdout.splitlines(),strict=True):
        decimal,token = line.decode().split()
        assert struct.pack('<d',float(decimal)) == struct.pack('<d',src)
        assert struct.pack('<d',float.fromhex(token)) == struct.pack('<d',src)
        assert hexadecimal(token) == exact(src)


def main():
    words = []
    digests = {}
    def data(p):
        raw = p.read_bytes()
        digests[str(p.relative_to(REVIEW))] = hashlib.sha256(raw).hexdigest()
        return raw
    short = {p.name:audit_short(data(p),words) for p in (CROSS/'leaves.json',FLOW/'paths.json')}
    cut = {tag:audit_cut(data(FLOW/(tag+'.json')),words)
           for tag in ('base','small','predecessor','cut_negative','cut_positive')}
    hexa = {tag:audit_hex(data(TRAP/(tag+'-leaves.jsonl.gz')),words)
            for tag in ('certificate','comparison')}
    cases = conversions(words)
    for p in (FLOW/'launches.json', FLOW/'solve.py', FLOW/'launch.py', CROSS/'proof.py',
              TRAP/'derive.py', TRAP/'terminal.py', NEG/'collect.py', NEG/'run.py'):
        data(p)
    native(words)
    print(json.dumps(dict(result='PASS_STAGE_4_SERIALIZATION',short=short,
                          exact_decimal=cut,hexadecimal=hexa,conversion_cases=cases,
                          cpp_print_pairs=len(words),sha256=digests),indent=2))


if __name__ == '__main__':
    main()
