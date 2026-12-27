"""Independent integer/rational oracles against the actual Stage 1 primitives."""
import ctypes as C
import hashlib
import importlib.util
import json
import lzma
import math
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as Q

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RT = ROOT / 'review/rt-independent'
WORK = ROOT / 'tmp/interval-independent/rt'
P, I, L, U = C.c_void_p, C.c_int, C.c_int64, C.c_uint64
rng = random.Random(277)
UNIT, MU = 1 << 32, 722873400
T, R = Q(65, 64), Q(5, 4)


def load(name):
    spec = importlib.util.spec_from_file_location('audited', RT / name)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def native(work, kind):
    path = work / (kind + '.so')
    cmd = [os.getenv('CXX', 'clang++'), '-std=c++20', '-O3', '-ffp-contract=off',
           '-pthread', '-fPIC', '-shared', '-fsanitize=undefined', '-fsanitize-trap=undefined',
           '-D' + kind, '-I', RT, HERE / 'probe.cpp', '-o', path]
    if kind == 'RES':
        if os.getenv('GMP_PREFIX'):
            base = Path(os.environ['GMP_PREFIX']).resolve()
            cmd += ['-isystem', base / 'include', '-L' + str(base / 'lib'),
                    '-Wl,-rpath,' + str(base / 'lib')]
        cmd += ['-lgmpxx', '-lgmp']
    subprocess.run(cmd, check=True)
    return C.CDLL(str(path))


def array(kind, seq):
    return (kind * len(seq))(*seq)


def word(x):
    return x.to_bytes(16, 'little', signed=True)


def residual(lib):
    fields = load('residual/proof.py').proth()  # supply the actual test moduli only
    assert len(set(p for p, g in fields)) == len(fields) == 22
    lib.pair_ops.argtypes = [U, U, P, P, P]
    lib.transform.argtypes = [U, U, I, I, P]
    lib.centered.argtypes = [P] * 3
    lib.centered.restype = lib.pair_ops.restype = lib.transform.restype = None
    pairs = points = 0
    for p, g in fields:
        assert (1 << 61) < p < 1 << 62 and p % 2 and pow(g, 1 << 31, p) == p - 1
        edges = [0, 1, 2, p // 2, p - 1, p, p + 1, 2**64 - 1, 2**650, 10**220 - 1]
        edges += [-v for v in edges[1:]]
        cases = [(a, b) for a in edges for b in edges]
        cases += [(rng.randrange(-2**650, 2**650), rng.randrange(-2**650, 2**650))
                  for _ in range(64)]
        for a, b in cases:
            out = (U * 8)()
            lib.pair_ops(p, g, str(a).encode(), str(b).encode(), out)
            expected = [a, b, a+b, a-b, a*b, 2*a, 4*b, pow(a, -1, p) if a % p else 0]
            assert list(out) == [v % p for v in expected]
            pairs += 1
        for n in (1024, 4096):
            x = [0] * n
            active = [0, 1, 17, n//2-1, n//2, n-3, n-1]
            for k in active:
                x[k] = rng.randrange(1, p)
            for inverse in (0, 1):
                data = array(U, x)
                lib.transform(p, g, n, inverse, data)
                root = pow(g, (-1 if inverse else 1) * (2**32 // n), p)
                # Direct DFT by monomials (no bit reversal or butterflies).
                y = [0] * n
                for k in active:
                    step = pow(root, k, p)
                    t = x[k]
                    for j in range(n):
                        y[j] += t
                        t = t * step % p
                assert list(data) == [v % p for v in y]
                points += n
    modulus = math.prod(p for p, g in fields)
    half = modulus // 2
    pg = array(U, sum((list(z) for z in fields), []))
    cases = [0, 1, -1, half, -half, half+1, -half-1, modulus, -modulus]
    cases += [rng.randrange(-2*modulus, 2*modulus) for _ in range(256)]
    for z in cases:
        buf = C.create_string_buffer(500)
        lib.centered(pg, array(U, [z % p for p, g in fields]), buf)
        assert int(buf.value) == (z+half) % modulus - half

    # Independently sum the signed-mode absolute mass from the refined input.
    source = ROOT / 'output/verification/inputs/rt/RefAplusB.dat.xz'
    raw = lzma.decompress(source.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
    lines = raw.splitlines()
    mass = 0
    for i in range(4):
        rows = lines[12+7*i][3:-3].split(b')),((')
        assert len(rows) == 450
        for j, row in enumerate(rows):
            cells = row.split(b'),(')
            assert len(cells) == 1350
            for k, cell in enumerate(cells):
                a, b = cell.split(b',')
                mass += (abs(int(a)) + abs(int(b))) * (2 if j else 1) * (2 if k else 1)
    assert modulus > 48 * mass**2
    return dict(pairs=pairs, DFT_entries=points, CRT_tests=len(cases), mass=mass,
                CRT_range_factor_floor=modulus // (48 * mass**2))


def dot(lib):
    lib.verify.argtypes = [I] * 3 + [P] * 6 + [I]
    scale, shift, grid = 2**50, 2**23, 2**27
    maxi = 2**31 - 1

    def test(h, matrix, eta, x, p, reject=False):
        n, rows = len(x), len(h)
        result = (L * 6)()
        data = [array(I, h), array(L, matrix), array(L, eta), array(I, x), array(I, [p])]
        status = lib.verify(2, n, rows, *data, result, 1)
        if reject:
            assert status == 1
            return
        assert status == 0
        b = [(v + shift//2) // shift for v in matrix]
        e = [v - t*shift for v, t in zip(matrix, b, strict=True)]
        mass = sum(map(abs, x))
        d = h[0] * 2**p
        def defect(m, s):
            return sum(h[k] * abs(sum(v*c for v, c in zip(m[k::rows], x, strict=True))
                                  - (s * 2**p if k == 0 else 0)) for k in range(rows))
        loss = sum(abs(v * x[i//rows]) * h[i % rows] for i, v in enumerate(e))
        width = sum(abs(a)*b for a, b in zip(x, eta, strict=True))
        exact = [Q(defect(b, grid), grid*d), Q(loss, scale*d), Q(width, scale*d),
                 Q(mass, d), Q(mass, 2**p)]
        hits = sum(bool(v and x[i//rows]) for i, v in enumerate(b))
        assert list(result) == [math.ceil(v*2**40) for v in exact] + [hits]
        assert (defect(matrix, scale)+width) * 2**40 <= sum(result[:3]) * scale*d

    for p in range(16, 35):
        for _ in range(10):
            x = [rng.randrange(-2**14, 2**14) for _ in range(8)]
            mat = [rng.randrange(-8*scale, 8*scale) for _ in range(8*23)]
            mat[:15] = [shift*j+shift//2+delta for j in range(-2, 3) for delta in (-1, 0, 1)]
            test([rng.choice([1, 6, 25, 64]) for _ in range(23)], mat,
                 [rng.randrange(scale) for _ in x], x, p)
    for sign in [-1, 1]:
        test([64]*109999, [sign*maxi*shift]*109999, [scale-1], [maxi], 34)
    bad = [(0, 0, 0, 1, 16), (65, 0, 0, 1, 16), (1, 0, -1, 1, 16),
           (1, 0, scale, 1, 16), (1, -16*scale, 0, 1, 16),
           (1, 16*scale-1, 0, 1, 16), (1, -16*scale+1, 0, 1, 16),
           (1, 0, 0, -2**31, 16), (1, 0, 0, 0, 16),
           (1, 0, 0, 1, 15), (1, 0, 0, 1, 35)]
    for h, v, e, a, p in bad:
        test([h], [v], [e], [a], p, reject=True)
    test([1]*12, [15*scale]*12, [0], [maxi], 16, reject=True)
    return dict(accepted=192, rejected=len(bad)+1, max_rows=109999)


def matrix(lib):
    fp, S = 2**71, 2**48
    lib.floor71.argtypes = [P, P]
    lib.floor71.restype = None
    lib.construct.argtypes = [I]*6 + [P]*7 + [I]
    values = [-2**127, 2**127-1]
    values += [i*fp + j for i in (-33, -2, -1, 0, 1, 2, 33) for j in (-1, 0, 1)]
    values += [rng.randrange(-2**127, 2**127) for _ in range(5000)]
    for v in values:
        answer = C.create_string_buffer(16)
        lib.floor71(word(v), answer)
        assert int.from_bytes(answer.raw, 'little', signed=True) == v // fp
    m = load('inverse/matrix.py')
    data = m.data()
    checked = columns = weights = 0
    max_kernel = parameter_peak = 0
    for tag, spec in m.SPECS.items():
        M, N, H = spec
        nd = len(H)
        rows, n, idx = m.layout(*spec)
        if tag == 'primary':
            # Capture pre-narrowing Python integers and compare actual NumPy assignment.
            entries = [0]*len(rows)
            packed = np.zeros(len(rows), dtype=np.int64)
            m.parameter(data, idx, entries)
            m.parameter(data, idx, packed)
            parameter_peak = max(map(abs, entries))
            assert entries == packed.tolist() and parameter_peak < 2**54
        keys = [r for r in rows[:n] if r != (3, 1, 0, 0)]
        # One low and one high signed mode per field, plus an interior sample.
        selected = []
        for u in range(nd):
            group = [k for k in keys if k[0] == u]
            selected += [group[0], group[-1], rng.choice(group)]
        lookup = np.array(selected, dtype=np.int32)
        kernels, div = m.kernel_table(data, nd)
        w = m.weights(N+100)
        def unpack(a):
            return [int.from_bytes(a[k:k+16], 'little', signed=True) for k in range(0, len(a), 16)]
        table = unpack(kernels.tobytes())
        max_kernel = max(max_kernel, max(map(abs, table)))
        assert max_kernel < 2**80 and np.abs(div).max() <= 2
        exact = {(a, b): math.floor(S*T**a*R**b)
                 for a in range(-40, 41) for b in range(1-N, 101)}
        assert list(exact.values()) == unpack(w.tobytes())
        weights += len(exact)
        vals = np.zeros((len(selected), len(rows)), dtype=np.int64)
        loss = np.zeros(len(selected), dtype=np.int64)
        args = [idx, lookup, kernels, w, div, vals, loss]
        assert lib.construct(M+40, N+100, nd, len(rows), len(selected), -1,
                             *(a.ctypes.data for a in args), 2) == -1
        positions = {r:i for i, r in enumerate(rows)}
        for col, (field, i, j, imag) in enumerate(selected):
            actual = vals[col].tolist()
            actual[col] -= 4*S  # our compact sample uses a different column order
            peak = rem_fee = 0
            sect = 2*field - 1 + j%2 if field else 0
            for u in range(nd):
                h = 1 if u else 2
                den, num = 5**h, 4**h
                gam = int(div[sect, u])
                for f in range(int(u==3), M+40, 2):
                    if abs(f-i)>40:
                        continue
                    B = f * 2**31
                    l = r = sr = si = 0
                    for k in reversed(range(int(u==0), j+101, h)):
                        a, b = f-i, k-j
                        z = y = 0
                        for t in ({-i, i} if i else {0}):
                            sign = -1 if t < 0 and imag else 1
                            for v in ({-j, j} if j else {0}):
                                if abs(f-t)<=40 and abs(k-v)<=100:
                                    off = 2 * (((sect*nd+u)*41+abs(f-t))*101+abs(k-v))
                                    z += sign * table[off]
                                    y += sign * (-1 if f<t else 1) * table[off+1]
                        if a == 0 and b < 0 and b%2:
                            z += (-1)**((-b-1)//2) * gam * (MU << 40)
                        if imag:
                            z, y = -y, z
                        peak = max(peak, 1 + max(abs(z), abs(y))//fp)
                        wr, wi = (t*exact[a,b]//fp for t in (z,y))
                        factor = 4*(1+bool(f))*(1+bool(k))//((1+bool(i))*(1+bool(j)))
                        index = positions[u, f, k, 0]
                        left, dl = divmod(actual[index], factor)
                        right, dr = divmod(actual[index+1] if f else 0, factor)
                        assert not (dl or dr)
                        D, E = MU*(k+1), MU*(k+h-1)
                        real = den*(D*left-B*right-UNIT*wr) + num*(E*l+B*r+UNIT*sr)
                        imag_part = den*(D*right+B*left-UNIT*wi) + num*(E*r-B*l+UNIT*si)
                        rem_fee = max(rem_fee, 1+(abs(real)+abs(imag_part))//(UNIT*den))
                        sr, si, l, r = wr, wi, left, right
                        checked += 1
            assert int(loss[col]) == rem_fee+4*peak and rem_fee < 10000 and peak <= 32
            columns += 1
        # A deliberately oversized nonnegative multiplier must be rejected.
        args[3] = np.frombuffer(word(2**112)*len(exact), dtype=np.uint8)
        assert lib.construct(M+40, N+100, nd, len(rows), 1, -1,
                             *(a.ctypes.data for a in args), 1) == 0
    return dict(floor_cases=len(values), weights=weights, columns=columns,
                signed_equations=checked, kernel_peak=max_kernel, parameter_peak=parameter_peak,
                oversized_weight_rejections=len(m.SPECS))


def exterior(lib):
    e = load('exterior/proof.py')
    lib.box.argtypes = [I]*6 + [P]*4
    lib.box.restype = L
    lib.proposed.argtypes = [L, L, P, P, I, P]
    lib.proposed.restype = None
    mirrors = [math.floor(2**48 * R**(-2*i)) for i in range(101)]
    times = [math.ceil(2**30 * T**i) for i in range(-40, 41)]
    assert min(times) > 0 and max(times) < 2**31
    profiles = []
    src = e.source(e.coarse())
    peak = 0
    for sharp, weights in [(False, [20,60,6,25]), (True, [1,1])]:
        for i in range(3 if sharp else 7):
            tab, meta, *_ = e.profiles(src, sharp, i, weights)
            peak = max(peak, max(map(abs, tab)))
            count = len(meta) // 3
            assert count <= 324 and peak < 2**47
            for t in sorted({0, count//2, count-1}):
                profiles.append((tab[444*t:444*(t+1)], meta[3*t:3*t+3]))
    for h in (1, 2):
        for a in (-40, -1, 0, 1, 40):
            profiles.append(([rng.randrange(-2**26,2**26) for _ in range(444)], [h,a,60]))
    boxes = [(0,0,0,0), (0,4,1,1), (3,13,50,50), (4,80,100,100),
             (40,42,121,121), (48,48,122,122), (40,46,123,125),
             (1,1599,124,4798), (701,799,2211,2399), (1599,1599,4799,4799)]
    checks = corners = negative = 0
    for l, r, p, q in boxes:
        for line, meta in profiles:
            h, a, weight = meta
            w, v = 5**h, 4**h
            start = -min(121, p)
            norm = eps = 0
            values = {}
            for b in range(100, max(start-h, -p)-1, -1):
                vx, vy, prev_x, prev_y, prev_fee = values.get(b+h, (0,0,0,0,0))
                k = p+b
                X = MU*((p+q)//2+b+1)
                B = 2**31*((l+r)//2+a)
                fx = fy = fee = 0
                if b >= start:
                    fx, fy = line[2*(b+121):2*(b+122)]
                    fee = 2
                    if p and k+p <= 100:
                        i = 2*(k+p+121)
                        for part, t in enumerate(line[i:i+2]):
                            correction = int(Q(t*mirrors[p], 2**48))  # truncation toward zero
                            assert abs(t*R**(-2*p)-correction) < Q(3,2)
                            negative += int(t < 0)
                            if part:
                                fy += correction
                            else:
                                fx += correction
                        fee += 6
                def error(D, F, x, y):
                    return (w*(D*x-F*y-UNIT*fx) + v*((D+(h-2)*MU)*vx+F*vy+UNIT*prev_x),
                            w*(D*y+F*x-UNIT*fy) + v*((D+(h-2)*MU)*vy-F*vx+UNIT*prev_y))
                x = y = 0
                if b >= start:
                    guess = (L*2)()
                    rx, ry = error(X, B, 0, 0)
                    lib.proposed(X, B, word(-rx), word(-ry), w, guess)
                    x, y = guess
                values[b] = (x, y, fx, fy, fee)
                cost = sum(map(abs, error(X, B, x, y)))
                cost += MU*((q-p)//2)*(abs(w*x+v*vx)+abs(w*y+v*vy))
                cost += 2**30*(r-l)*(abs(w*x-v*vx)+abs(w*y-v*vy))
                for m0 in sorted({l, r}):
                    for n0 in sorted({p, q}):
                        D, F = MU*(n0+b+1), 2**31*(m0+a)
                        assert sum(map(abs, error(D, F, x, y))) <= cost
                        corners += 1
                cost += UNIT * (w*fee+v*prev_fee)
                min_x = MU*(k+1)
                min_b = min(abs(l+a), abs(r+a))*2**31 if (l+a)*(r+a)>0 else 0
                g = max(min_x, min_b, math.floor(Q(7,10)*(min_x+min_b)))
                assert g*g <= min_x**2 + min_b**2
                eps += math.ceil(Q(cost, w*g))
                norm += (2 if not p and k else 1)*(abs(x)+abs(y))
            charge = norm + (2 if not p else 1) * Q(3*w, 2*(w-v))*eps
            target = 60
            expect = math.ceil(charge * weight * times[40+abs(l+a)-l] / (target*2**33))
            actual = lib.box(l, r, p, q, target, 1, *(array(L, t) for t in (line,meta,mirrors,times)))
            assert actual == expect >= 0
            checks += 1
    return dict(single_line_boxes=checks, affine_corners=corners, negative_mirrors=negative,
                profile_peak=peak)


def geometry():
    e = load('geometry/echo.py')
    def atan(x):
        terms = [Q((-1)**j, (2*j+1)*x**(2*j+1)) for j in range(381)]
        return sum(terms[:-1]), sum(terms)
    lo, hi = e.pi_pair()
    a, b = atan(2)
    c, d = atan(3)
    assert lo <= 4*(a+c) < 4*(b+d) <= hi
    args = [(Q(x), n) for n in (120,180) for x in ['0','1e-110','1','1.056','11','11.5','13']]
    for x, n in args:
        l, u = e.exp_pair(x, n)
        # Taylor on x/16 with the entire omitted tail bounded by twice its first term.
        y = x/16
        t = total = Q(1)
        for k in range(1, 228):
            t *= y/k
            total += t
        assert l <= total**16 <= (total+2*t*y/228)**16 <= u
    for x in [Q(1,3), Q(-1,3), Q(0), Q(-1,10**91), Q(9,10**90)]:
        assert Q(e.down(x)) <= x <= Q(e.up(x)) <= Q(e.down(x)) + Q(1,10**90)
    total = 0
    for n in (3, 17, 225):
        poly = [(rng.randrange(-2**650,2**650),rng.randrange(-2**650,2**650)) for _ in range(n)]
        lo, hi = e.circle(poly, 16)
        for k in range(19):
            a, b, d = 19**2-k*k, 38*k, 19**2+k*k
            for _ in range(4):
                v = e.rotation(poly, a, b, d)
                x, y, den = 0, 0, 1
                for r, s in reversed(poly):
                    den *= d
                    x, y = r*den+x*a-y*b, s*den+x*b+y*a
                assert abs(v*den-x) < 2*n*den
                assert lo <= Q(x, den*e.SCALE) <= hi
                a, b = -b, a
                total += 1
    return dict(pi=1, exp=len(args), rotations=total, decimal_rounding=5)


def main():
    if not __debug__ or sys.byteorder != 'little':
        raise SystemExit('Use Python without -O and a little-endian host')
    WORK.mkdir(parents=True, exist_ok=True)
    report = {}
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        for kind, run in [('RES', residual), ('DOT', dot), ('MATRIX', matrix), ('BOX', exterior)]:
            report[kind] = run(native(Path(tmp), kind))
    report['geometry'] = geometry()
    files = ['residual/res.cpp','residual/proof.py','inverse/dot.cpp','inverse/matrix.cpp',
             'inverse/matrix.py','exterior/box.cpp','exterior/proof.py','geometry/echo.py']
    report['sha256'] = {f:hashlib.sha256((RT/f).read_bytes()).hexdigest() for f in files}
    report['result'] = 'PASS_STAGE_1_PRIMITIVE_CHECKS'
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
