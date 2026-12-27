"""Read the two raw references and evaluate weighted norms with Python integers."""
from fractions import Fraction as Q
from hashlib import sha256
import lzma
from pathlib import Path

TABLES = Path(__file__).resolve().parents[3] / 'output/verification/inputs/rt'
COARSE = '5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
REFINED = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
MU = Q(722873400, 1 << 32)


def need(test, *why):
    if not test:
        raise ValueError(*why)


def parse(raw, scalar_bits, field_bits, rows, cols):
    """Validate the format and yield one integer time row at a time."""
    lines = iter(raw.splitlines())
    def head(*items):
        for word in items:
            need(next(lines, None) == word.encode('ascii'), 'format', word)
    head('mu_MultiField', 'DyadicQ', f'TwoExp -{scalar_bits}')
    key, word = next(lines).split()
    need(key == b'coeff', 'parameter')
    yield Q(int(word), 1 << scalar_bits)
    head('MultiField', 'num_comp 4')
    for f in range(1, 5):
        head('Field', f'TwoExp -{field_bits}', 'off_m 0', 'off_n 0',
             f'num_m {rows}', f'num_n {cols}')
        data = next(lines)
        need(data.startswith(b'(((') and data.endswith(b')))'), 'array')
        fields = data[3:-3].split(b')),((')
        need(len(fields) == rows, 'time count')
        for m, field in enumerate(fields):
            terms = field.split(b'),(')
            need(len(terms) == cols, 'radial count')
            vals = []
            active = m % 2 == int(f == 4)
            for n, term in enumerate(terms):
                a, b = map(int, term.split(b','))
                if a or b:
                    need(active and (f != 1 or n % 2 == 1), 'parity', f, m, n)
                    need(m or b == 0, 'imaginary zero-mode')
                    need((f,m,n) != (4,1,0) or a == 0, 'gauge')
                    vals.append((n,a,b))
            yield f,m,vals
    need(next(lines,None) is None, 'trailing bytes')


def weights(a, b, count):
    """Numerators of c_i (a/b)^i with common denominator b^(count-1)."""
    return [(1 if i == 0 else 2) * a**i * b**(count-1-i) for i in range(count)]


def tables(folder=TABLES):
    path = Path(folder)
    raw = (path/'RefA.dat').read_bytes()
    need(sha256(raw).hexdigest() == COARSE, 'coarse hash')
    coarse = parse(raw, 32, 70, 41, 101)
    need(next(coarse) == MU, 'unexpected mu')
    a = {}
    for f,m,row in coarse:
        for n,x,y in row:
            a[f,m,n] = x,y
    v,w = weights(65,64,41),weights(5,4,101)
    mass = sum((abs(x)+abs(y))*v[m]*w[n] for (_,m,n),(x,y) in a.items())
    size = Q(mass,(1<<70)*64**40*4**100)
    need(size < Q('14.426'), 'coarse norm')
    raw = lzma.decompress((path/'RefAplusB.dat.xz').read_bytes())
    need(sha256(raw).hexdigest() == REFINED, 'refined hash')
    refined = parse(raw, 650, 650, 450, 1350)
    b = abs(next(refined)-MU)
    v,w = weights(65,64,450),weights(5,4,1350)
    total = 0
    for f,m,row in refined:
        for n,x,y in row:
            u,z = a.pop((f,m,n), (0,0))
            total += (abs(x-(u<<580)) + abs(y-(z<<580))) * v[m] * w[n]
    # Coarse terms absent from the refined table's nonzero support.
    for (_,m,n),(x,y) in a.items():
        total += ((abs(x)+abs(y))<<580) * v[m] * w[n]
    gap = Q(total,(1<<650)*64**449*4**1349)
    need(b <= Q(43,1<<40) and gap < Q(94,1<<32), 'reference displacement')
    return size, b, gap
