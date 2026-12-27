"""Compile real headers, exercise each overload, compare against oracle.py."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product, combinations_with_replacement, islice
import json
from pathlib import Path
import platform
import random
import struct
import subprocess as sp
import tempfile

from oracle import INF, ONE, SIGN, bounds, exp_bounds, rounded, tails, value

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEGACY = 'plan/centre_cone/bondi_stage4_fast_null.cpp'
HEADERS = {
    'escape': (1, 'review/escape-independent/trapping/interval.hpp', '77f0cf28df2cdea3858fdff5539382ddb4b63ab74bf6f45e2e04329ffa11bbe9'),
    'trapping': (2, 'review/trapping-independent/range.hpp', '497282379ed6cebeba121ac5d6d85a37183e353b2bdffd87a9ff5ad6a643c0f7'),
    'negative': (3, 'review/negative-independent/bounds.hpp', 'ad2198c34880b16c5675a4df2c30a69f607172b85c0d62c709d383101a1e11e8'),
    'fixed': (4, '4c82e370b0a9ddbd33b2043fd07682d4af448a08:'+LEGACY, '5b301d938ea6ffad1f52258bb0da8c3481abe1bf1483e95de25cb707a9978316'),
    'historical': (4, '9cac11a3990cd2580a6ceb40a1ff3cd79c53c188:'+LEGACY, 'ec08de9043d04c31211532fd8a1cbd347c28cc26adc82066eea9ac86e5234ff4'),
}
FLAGS = {1: ['-ffp-contract=off','-frounding-math'],
         2: ['-ffp-model=strict','-ffp-contract=off','-Wall','-Wextra','-Wpedantic'],
         3: ['-Wall','-Wextra','-fno-fast-math','-ffp-contract=off','-frounding-math'],
         4: ['-ffp-contract=off','-frounding-math']}
NAMES = ('_ mul add sub neg scalar_left scalar_right div inv sq meet hull widen mag exp log '
         'rat unit inside valid const_neg const_pos times_pos over part minabs attenuation lift witness '
         'moment1 moment2 moment3 upper_add upper_scale block_apply upper_join_norm').split()
U = 1023 << 52
TWO = 1024 << 52
ZERO = (0, 0)
REQUEST = struct.Struct('<5Q')
RESULT = struct.Struct('<3Q')
SEED = 1493107


def check(ok, *info):
    if not ok:
        raise ArithmeticError(*info)


def source(name):
    target, path, digest = HEADERS[name]
    data = sp.check_output(['git', 'show', path], cwd=ROOT) if ':' in path else (ROOT/path).read_bytes()
    check(sha256(data).hexdigest() == digest, 'unexpected source', name)
    if name == 'fixed':
        check(data == (ROOT/LEGACY).read_bytes(), 'fixed source drift')
    return target, data


def compile_one(folder, target, data, zig, mode):
    folder.mkdir()
    (folder/'subject.hpp').write_bytes(data)
    dest = folder/'probe'
    cxx = ['clang++']
    args = ['-std=c++20','-DTARGET='+str(target),'-I',str(folder),*FLAGS[target],str(HERE/'binary.cpp')]
    if mode == 'zig':
        sp.run([zig,'c++','-O3',*args,'-c','-o',folder/'zig.o'], check=True)
        sp.run([*cxx,folder/'zig.o','-o',dest], check=True)
    elif mode == 'unsafe':
        proc = sp.run([*cxx,'-std=c++20','-x','c++','-fsyntax-only','-O3','-ffast-math',
                       str(folder/'subject.hpp')], capture_output=True)
        check(proc.returncode and (b'FENV_ACCESS' in proc.stderr or b'fast math' in proc.stderr or
                                   b'unsafe math' in proc.stderr), 'fast-math compile not rejected', proc.stderr)
    else:
        flags = {'opt':['-O3'], 'debug':['-O0'],
                 'ubsan':['-O1','-fsanitize=undefined','-fno-sanitize-recover=all']}[mode]
        sp.run([*cxx,*flags,*args,'-o',dest], check=True)
    return dest


def ordered(a,b):
    return (a,b) if value(a) <= value(b) else (b,a)


def pairs():
    # Cartesian interval product including both zeros, subnormals and adjacent words.
    small = [TWO, U+1, U, U-1, 1 << 52, 1, 0]
    lattice = [v | SIGN for v in small] + small[::-1]
    boxes = list(combinations_with_replacement(lattice, 2))
    yield from product(boxes, repeat=2)
    rng = random.Random(SEED)
    for e in range(2047):
        k = e << 52
        for j in (k, k+1, k+(1 << 52)-1):
            yield (j,j), (SIGN | (U+1), SIGN | (U+1))
            yield (j|SIGN,j), (U-1,U+1)
            yield (U|SIGN, U+1), (j,j)
    def word():
        m = rng.choice([rng.randrange(INF), rng.randrange(1010 << 52, 1035 << 52),
                        rng.choice([0, 1, (1<<52)-1, INF-1, U, TWO])])
        return m | (rng.getrandbits(1) << 63)
    for _ in range(16000):
        yield ordered(word(),word()), ordered(word(),word())


def requests(t):
    def jobs(op, x, y, result, label=''):
        if result is None:
            status, ends = 1, ZERO
        elif any((z & ~SIGN) == INF for z in result):
            status, ends = 2, ZERO
        else:
            status, ends = 0, result
        return (REQUEST.pack(op,*x,*y), status, ends, label)

    def boolean(b):
        return (U,U) if b else ZERO

    for op in range(90,95):
        yield jobs(op,ZERO,ZERO,ZERO if op == 94 else None)
    if t != 4:
        for w in [(U,0),(0,INF),(INF|SIGN,0),(INF+(1<<51),0),(0,INF+(1<<51))]:
            # Comparing a quiet NaN may raise invalid. Neither acceptance nor
            # an unchecked flag is permitted.
            yield jobs(19,w,ZERO,ZERO,'malformed')
    for x,y in pairs():
        a,b,c,d = map(value,x+y)
        def mul(c,d):
            p = a*c,a*d,b*c,b*d
            return bounds(min(p),max(p),ONE)
        def kind(l,h):
            return 'N' if h < 0 else 'P' if l > 0 else 'Z' if l == h else 'L' if h==0 else 'R' if l==0 else 'M'
        z = mul(c,d)
        yield jobs(1,x,y,z,kind(a,b)+kind(c,d))
        yield jobs(2,x,y,bounds(a+c,b+d))
        yield jobs(3,x,y,bounds(a-d,b-c))
        yield jobs(4,x,y,bounds(-b,-a))
        scalar = mul(c,c)
        if t != 3:
            yield jobs(5,x,y,scalar,'negative' if c < 0 else '')
        if t != 4:
            yield jobs(6,x,y,scalar,'negative' if c < 0 else '')
            if c > 0 or (t == 2 and d < 0):
                l,h = rounded(ONE*ONE,d),rounded(ONE*ONE,c,True)
                q = (l,h) if max(l & ~SIGN,h & ~SIGN) == INF else mul(value(l),value(h))
            else:
                q = None
            yield jobs(7,x,y,q)
        if a > 0 or (t == 2 and b < 0):
            yield jobs(8,x,y,(rounded(ONE*ONE,b),rounded(ONE*ONE,a,True)))
        elif t != 4:
            yield jobs(8,x,y,None)
        near,far = max(0,a,-b),max(-a,b)
        if t != 4:
            yield jobs(9,x,y,bounds(near*near,far*far,ONE))
            yield jobs(10,x,y,bounds(max(a,c),min(b,d)) if max(a,c)<=min(b,d) else None)
            k = abs(c)
            yield jobs(12,x,(y[0]&~SIGN,)*2,bounds(a-k,b+k))
            yield jobs(13,x,y,bounds(far,far))
            yield jobs(19,x,y,boolean(True))
        yield jobs(11,x,y,bounds(min(a,c),max(b,d)))
        if t == 1:
            yield jobs(17,x,y,bounds(max(a,0),min(b,ONE)) if b>=0 and a<=ONE else None)
            yield jobs(18,x,y,boolean(c<a and b<d))
        if t == 4:
            yield jobs(18,x,y,boolean(c<=a and b<=d))
        if t == 3:
            if c>=0:
                yield jobs(22,x,y,z)
            yield jobs(23,x,y,bounds(a*ONE,b*ONE,c) if c>0 else None)
            yield jobs(25,x,y,bounds(near,near))
        if t in (3,4):
            yield jobs(24,x,y,bounds(min(a,0),max(b,0)))
    if t in (1,2):
        rng = random.Random(SEED+1)
        m = (1<<31)-1 if t == 1 else 1<<53
        cases = [(a,b) for a in (-m,-1,0,1,m) for b in (1,3,10,m)]
        cases += [(rng.randint(-m,m),rng.randint(1,m)) for _ in range(2000)]
        if t == 1:
            cases += [(-1<<31,3),(7,-3),(-7,-10),(-1<<31,-1<<31)]
            yield jobs(16,(1,0),ZERO,(INF,INF))
        else:
            cases += [(m+1,1),(-m-1,1),(1,m+1),(1,0),(1,-1),(-1<<63,1)]
        for n,d in cases:
            z = None if t==2 and (abs(n)>m or d<=0 or d>m) else bounds(n*ONE,n*ONE,d)
            yield jobs(16,(n%(1<<64), d%(1<<64)),ZERO,z)
        yield jobs(20,ZERO,ZERO,bounds(-ONE,-ONE,10))
        yield jobs(21,ZERO,ZERO,bounds(ONE,ONE,10))

    rng = random.Random(SEED+2)
    def funcs(op,words):
        for a in words:
            yield jobs(op,(a,a),ZERO,ZERO,'function')
        for _ in range(3000):
            yield jobs(op,ordered(rng.choice(words),rng.choice(words)),ZERO,ZERO,'function')
    if t != 3:
        limit = 10 if t==2 else 8
        knots = [rounded(i*ONE,256) for i in range(1,limit*256+1)]
        pos = [0,1,2,1<<52] + [w+j for w in knots for j in (-1,0,1) if w+j<=knots[-1]]
        pos.extend(rng.randrange(U-(6<<52),knots[-1]) for _ in range(1000))
        yield from funcs(14,pos+[w|SIGN for w in pos])
        if t != 4:
            for sign in (0,SIGN):
                yield jobs(14,((knots[-1]+1)|sign,)*2,ZERO,None)
            k = 20 if t==2 else 11
            lo,hi = U-(k<<52),U+(k<<52)
            logs = [x+j for x in range(lo,hi+1,1<<52) for j in (-1,0,1) if lo<=x+j<=hi]
            logs.extend(rng.randint(lo,hi) for _ in range(2200))
            yield from funcs(15,logs)
            for w in [0,U|SIGN,1,U+(21<<52)]:
                yield jobs(15,(w,w),ZERO,None)
    else:
        top = U-(6<<52)
        for i in range(4096):
            a,b = ordered(rng.randint(top,U) | SIGN,rng.randint(top,U))
            prev = (i%7-3)*ONE if i else 0
            for p in range(1,4):
                l,r = i**p,(i+1)**p
                q = bounds(prev,prev,l) if i else bounds(value(a),value(b),p)
                right = bounds(prev*p+(r-l)*value(a),prev*p+(r-l)*value(b),p*r)
                ends = (min(q[0],right[0],key=value),max(q[1],right[1],key=value))
                yield jobs(28+p,(a,b),(rounded(i*ONE),)*2,ends,'outward')
            x,y = [tuple(sorted(rng.randint(1,TWO) for _ in range(2))) for _ in range(2)]
            a,b,c,d = map(value,x+y)
            def upper(z,den=ONE):
                return rounded(z,den,True)
            yield jobs(32,x,y,(upper(a+c,1),upper(b+d,1)))
            yield jobs(33,x,y,(upper(a*c),upper(b*c)))
            yield jobs(34,x,y,(upper(a*c+b*d),upper(a*d+b*c)),'two_uppers')
            yield jobs(35,x,y,(max(x+y),)*2)
        for op,cap in [(26,top),(27,U-1)]:
            points = [0,SIGN,1,1<<52,cap-1,cap] + [rng.randrange(cap-(6<<52),cap) for _ in range(3500)]
            yield from funcs(op,points)
            for w in (1|SIGN,cap+1):
                yield jobs(op,(w,w),ZERO,None)


BITS = 224
@lru_cache(maxsize=65000)
def exp(x):
    return exp_bounds(x,ONE,BITS)


def function(op,a,b,l,h):
    a,b,l,h = map(value,(a,b,l,h))
    if l > h:
        return False
    if op == 27:
        return l==h and h*(ONE-a) >= a*ONE
    if op == 15:
        return exp(l)[1]*ONE <= a<<BITS and exp(h)[0]*ONE >= b<<BITS
    if op == 26:
        a,b = -b,-a
    return l<<BITS <= exp(a)[0]*ONE and h<<BITS >= exp(b)[1]*ONE


def stream(t, bins):
    counts, flags, signs = Counter(),Counter(),Counter()
    ihash,ohash = sha256(),sha256()
    it = requests(t)
    while batch := list(islice(it,32768)):
        src = b''.join(job[0] for job in batch)
        ihash.update(src)
        ref = None
        for mode,exe in bins.items():
            raw = sp.check_output([exe],input=src)
            check(len(raw)==len(batch)*24,'short response',mode)
            if ref is not None:
                check(raw==ref,'toolchain mismatch',mode, t, len(src))
                continue
            ref = raw
            ohash.update(raw)
            for (job,expected,z,label),(code,l,h) in zip(batch,RESULT.iter_unpack(raw)):
                op,a,b,c,d = REQUEST.unpack(job)
                counts[NAMES[op] if op<90 else 'environment'] += 1
                flags[['finite','reject','bad_flags'][code]] += 1
                if label=='malformed' and code==2:
                    check(value(l)==value(h)==0, 'invalid input marked valid')
                    continue
                ok = code == expected
                if not code:
                    if label == 'function':
                        ok &= function(op,a,b,l,h)
                    elif label=='outward':
                        ok &= value(l)<=value(z[0]) and value(h)>=value(z[1])
                    elif label=='two_uppers':
                        ok &= value(l)>=value(z[0]) and value(h)>=value(z[1])
                    else:
                        ok &= (0 if l==SIGN else l,0 if h==SIGN else h)==z
                check(ok,t,op,[hex(w) for w in (a,b,c,d)],'got',code,hex(l),hex(h),'wanted',expected,*map(hex,z))
                if op == 1:
                    signs[label] += 1
                if label=='negative':
                    counts['of_which_negative_scalars'] += 1
    check(len(signs)==36,signs)
    return dict(requests=sum(flags.values()),ops=counts,outcomes=flags,product_sign_classes=signs,
                input_sha256=ihash.hexdigest(),output_sha256=ohash.hexdigest())


def negative_controls(root, old, fixed):
    results = {}
    witness = REQUEST.pack(5,U,TWO,SIGN|TWO,SIGN|TWO) + REQUEST.pack(28,U,TWO,0,0)
    for name,exe in [('historical',old),('fixed',fixed)]:
        (code,l,h),(other,p,q) = RESULT.iter_unpack(sp.check_output([exe],input=witness))
        check(all(value(w)%ONE==0 for w in (l,h,p)),'non-integral witness')
        z = [value(w)//ONE for w in (l,h,p)]
        check(not code and not other and p==q and z==([-2,-4,1] if name=='historical' else [-4,-2,0]),
              'bad control',name,z)
        results[name] = dict(endpoints=z[:2],accepted_in_wrong_box=bool(z[2]))
    # Each mutant must lose an actual point, not just change a hash or widen a bound.
    mutations = [
        ('upward_lower','escape','-(-a.l*b.l)','a.l*b.l',1,U+1,U+1,U+1),
        ('negative_left','trapping','if(a>=0) return','if(true) return',5,U,TWO,SIGN|TWO),
        ('negative_right','negative','return k>=0 ?','return true ?',6,U,TWO,SIGN|TWO),
        ('wrong_cross','negative','max(top*b.neg,neg*b.top)','min(top*b.neg,neg*b.top)',1,U|SIGN,TWO,U|SIGN),
        ('flush_upper','trapping','d=x.hi*y.hi','d=0.',1,1,1,U-(1<<52)),
        ('bad_exp','escape','v=v/I(40320)','v=v/I(40321)',14,U,U,0),
        ('bad_grid','trapping','c2(0.5)','c2(0.25)',14,U-(9<<52),U-(9<<52),0),
        ('bad_attenuation','negative','j%2?acc-term:acc+term','j%2?acc+term:acc-term',26,U-(6<<52),U-(6<<52),0),
    ]
    for key,name,orig,bad,op,a,b,c in mutations:
        t,data = source(name)
        check(data.count(orig.encode())==1,key,'ambiguous mutation')
        mutant = data.replace(orig.encode(),bad.encode())
        # For the two general products make the other endpoint different.
        d = U if key=='wrong_cross' else (0 if key=='flush_upper' else c)
        if key=='flush_upper':
            # Monotone all-positive inputs, so only x.hi*y.hi attains the upper bound.
            a,c,d=0,0,c
        exe = compile_one(root/key,t,mutant,None,'opt')
        code,l,h = RESULT.unpack(sp.check_output([exe],input=REQUEST.pack(op,a,b,c,d)))
        check(code==0,key,'no normal result')
        if op in (14,26):
            arg = value(a) if op==14 else -value(a)
            p,q = exp(arg)
            lost = value(l)<<BITS > q*ONE or value(h)<<BITS < p*ONE
        else:
            vals = [value(u)*value(v) for u in (a,b) for v in (c,d)]
            lost = value(l)*ONE>min(vals) or value(h)*ONE<max(vals)
        check(lost,key,'mutation did not exclude truth')
        results[key] = dict(excludes_true_value=True,ordered=value(l)<=value(h),
                            bits=[hex(z) for z in (l,h)])
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zig',type=Path,help='optional second Clang frontend (zig c++)')
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    report = dict(platform=platform.platform(),machine=platform.machine(),python=platform.python_version(),
                  compiler=sp.check_output(['clang++','--version'],text=True).splitlines()[0],
                  tests={p:sha256((HERE/p).read_bytes()).hexdigest() for p in ('binary.py','binary.cpp','oracle.py')},
                  seed=SEED,tails=tails(),routes={})
    check(all(tails().values()),'tail inequality')
    modes = ['opt','debug','ubsan']
    if args.zig:
        report['zig'] = sp.check_output([args.zig,'c++','--version'],text=True).splitlines()[0]
        modes.append('zig')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name,(t,path,digest) in HEADERS.items():
            _,data = source(name)
            if name=='historical':
                old = compile_one(root/name,t,data,None,'opt')
                report['control_source'] = dict(path=path,sha256=digest)
                continue
            bins = {mode:compile_one(root/(name+mode),t,data,args.zig,mode) for mode in modes}
            compile_one(root/(name+'unsafe'),t,data,None,'unsafe')
            r = stream(t,bins)
            report['routes'][name] = dict(path=path,sha256=digest,flags=FLAGS[t],builds=modes,
                                           fast_math_compile_rejected=True,identical_outputs=True,**r)
            print(name,r['requests'],r['outcomes'],flush=True)
            if name=='fixed':
                fixed = bins['opt']
        report['controls'] = negative_controls(root,old,fixed)
    report['status'] = 'PASS_SCOPED'
    payload = json.dumps(report,indent=2,sort_keys=True)+'\n'
    if args.out:
        args.out.write_text(payload)
    else:
        print(payload)


if __name__ == '__main__':
    main()
