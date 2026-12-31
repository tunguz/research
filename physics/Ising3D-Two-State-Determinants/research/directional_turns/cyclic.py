"""Regenerate the cyclic residue equations and check ideal membership over F3."""
from fractions import Fraction
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz_mpoly_ctx

HERE = Path(__file__).resolve().parent
R = fmpz_mpoly_ctx.get(('a', 'b', 'x', 'y', 'c', 'd'))
a, b, x, y, c, d = R.gens()
ZERO, ONE = R.constant(0), R.constant(1)
WEIGHTS = (1, 1, 1, 1, 1, 2)


def move(V, i, j):
    """Right multiply [[p+iq,u(r+is)],[v(r-is),p-iq]] by a block, uv=d."""
    p, q, r, s = V
    if i == j:
        A, B, k = a, b, 0
    elif i == -j:
        A, B, k = c, -c, 0
    else:
        A, B, k = x, y, 1 if (abs(j)-abs(i)) % 3 == 1 else -1
    return (p*A-q*B+k*d*r, q*A+p*B+k*d*s,
            k*p+r*A+s*B, k*q+s*A-r*B)


def rows(stop):
    front = {((1, 0, 0), 1): (ONE, ZERO, ZERO, ZERO)}
    traces = {}
    for n in range(2, stop+1):
        nxt = {}
        while front:
            (pos, i), V = front.popitem()
            for j in (-1, 1, -2, 2, -3, 3):
                p = list(pos)
                p[abs(j)-1] += 1 if j > 0 else -1
                if sum(map(abs, p)) > stop-n:
                    continue
                W = move(V, i, j)
                # Fold by reflections of axes 2 and 3 only. Sum all moves
                # from each representative, including duplicates.
                if abs(j) != 1:
                    if j < 0:
                        p[abs(j)-1] *= -1
                    j = abs(j)
                    p[4-j] = abs(p[4-j])
                else:
                    p[1], p[2] = abs(p[1]), abs(p[2])
                key = (tuple(p), j)
                if key in nxt:
                    W = tuple(left+right for left, right in zip(nxt[key], W))
                nxt[key] = W
        front = nxt
        if n % 2 == 0:
            traces[n] = sum((2*move(V, i, 1)[0] for (p, i), V in front.items()
                             if p == (0, 0, 0)), ZERO)
    return traces


def reduced(data):
    assert not data[2]
    out = {}
    for n, w in data.items():
        if n == 2:
            continue
        if n == 18:
            w = w-data[6]**3
            assert not w % 3
            w = w//3
        root = 3 if n % 6 == 0 else 1
        terms = {}
        for m, t in w.to_dict().items():
            assert sum(i*j for i, j in zip(m, WEIGHTS)) == n
            if t % 3:
                assert all(e % root == 0 for e in m)
                terms[tuple(e//root for e in m)] = int(t % 3)
        out[n] = R.from_dict(terms)
    return out


def case(red, q, omit=None):
    target = {}
    for line in (HERE/'pressure.tsv').read_text().splitlines()[1:]:
        n, f = line.split()
        val = int(n)*Fraction(f)/12
        assert val.denominator == 1
        target[int(n)] = int(val)
    assert [target[k] % 3 for k in range(4, 25, 2)] == [1,2,2,0,2,2,0,2,1,2,0]
    assert (target[6], target[18]) == (11, 100505204)
    # After eliminating d by R6, the last variable is the homogenizer.
    sub = d-red[6]+target[6]*q*d
    assert all(not m[-1] for m in (d-red[6]).to_dict())
    for n in (4, 12, 18, 8, 24, 10, 14, 16, 20, 22):
        if n == omit:
            continue
        degree = n//3 if n % 6 == 0 else n
        rhs = q*target[n]
        if n == 18:
            rhs -= (q*target[6])**3
            assert rhs % 3 == 0
            rhs //= 3
        yield degree, (red[n].compose(a, b, x, y, c, sub)-rhs*d**(degree//2)) % 3


def write(eq, goal, name):
    """Header, generators with positive degrees, targets with negative degrees."""
    with open(name, 'w') as f:
        print(len(WEIGHTS), *WEIGHTS, file=f)
        for degree, poly in eq + goal:
            terms = [(sum(int(k) << (6*i) for i, k in enumerate(m)), int(v) % 3)
                     for m, v in poly.to_dict().items() if v % 3]
            assert terms
            print(degree, len(terms), file=f)
            for pair in terms:
                print(*pair, file=f)


def exceptional():
    # Integral multiplicative constant term via its logarithmic derivative.
    g, coeff = [0], [1]
    for j in range(1, 10):
        walks = comb(4*j, 2*j)*sum(comb(2*j, k)**2*comb(2*k, k) for k in range(2*j+1))
        g.append(-2*(-4)**j*walks)
        value, rem = divmod(sum(g[k]*coeff[j-k] for k in range(1, j+1)), 4*j)
        assert not rem
        coeff.append(value)
    assert [v % 3 for v in coeff] == [1]+[0]*8+[2]
    print('First nonconstant exceptional residue is 2 t^36')


def check(exe, name, generators, goals, negative=False):
    f = exe.with_suffix('.in')
    write(generators, goals, f)
    result = run([exe], input=f.read_text(), capture_output=True, text=True)
    if negative:
        assert result.returncode == 1 and 'Nonzero remainder' in result.stderr
        print(name, 'rejected as required', flush=True)
    else:
        result.check_returncode()
        last = result.stdout.splitlines()[-1]
        assert last == f'Verified {len(goals)} containments'
        print(name, last, flush=True)


def verify():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    exceptional()
    data = rows(24)
    from cyclic_direct import compare
    compare(data)
    red = reduced(data)
    assert red[6] == x*x+2*x*c+2*y*y+2*y*c+d
    print('Residue polynomial sizes', [len(p) for p in red.values()], flush=True)
    with TemporaryDirectory() as folder:
        exe = Path(folder)/'macaulay'
        run(['c++', '-std=c++17', '-O3', HERE/'onsager_reversal_macaulay.cpp',
             '-o', exe], check=True)
        for q in (1, 2, 4, 5, 7, 8):
            check(exe, f'Q={q} mod 9', list(case(red, q)), [(-24, d**12)])
        for omit, label in ((4, 'pole'), (18, 'unit scale, m>0')):
            eq = list(case(red, 0, omit))
            check(exe, label+' c=0', eq+[(1, c)], [(-15, v**15) for v in (x, y)])
            check(exe, label+' c!=0', eq, [(-22, v**11*c**11)
                                           for v in (a-c, b+c, x-c, y+c)])
        check(exe, 'Straight locus control', eq, [(-4, a**4)], negative=True)


if __name__ == '__main__':
    verify()
