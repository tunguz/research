"""Check for extra crossings and stationary K using two cuts on the same (g,q) mesh.

Run from the PC-3461 root with Python 3 and a C++17 compiler. For the full
per-ray tables add --raw /path/to/empty/directory. No interval assertions.
"""
import argparse
import csv
import math
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Rounded centres used in the fixed-K derivative diagnostic, not the root finder.
CENTRES = [
    (0.2142857142857143, 0.3636363636363636),
    (0.2728044045205451, 0.3241414731771807),
    (0.2926829268292683, 0.2931034482758621),
    (0.3059576556786994, 0.2822040325060635),
    (0.3125, 0.2727272727272727),
    (0.3176123658018659, 0.2681678618074687),
]


def grid():
    g = sorted([i/80 for i in range(1, 80)] +
               [x for i in range(7, 11) for x in (2.**(-i), 1-2.**(-i))])
    return g, sorted(g + [2/3])


def grad(x):
    _, g, q, w, low, K, phase, kerr, mid, dg, dq, dw, v = x
    return (1-g)*(1-2*g*dg/dw/w), 1-2*q-2*q*(1-q)*dq/dw/w


def diagnostics(x):
    n, g, q, w, low, K, phase, kerr, mid, dg, dq, dw, v = x
    c, d = CENTRES[int(n)]
    a, b = grad(x)
    margin = -((g-c)*a + (q-d)*b)/((g-c)**2+(q-d)**2)
    trans = w*dw/(g*(1-g)*abs(dg)+q*(1-q)*abs(dq)+w*abs(dw))
    return margin, trans


def load(prefix):
    G, Q = grid()
    expected = [(g,q) for g in G for q in Q]
    with open(str(prefix)+'-rays.csv') as f:
        rows = list(csv.DictReader(f))
    assert [(float(r['g']),float(r['q'])) for r in rows] == expected
    for r in rows:
        assert all(int(r[k]) == 0 for k in ('start','down','unresolved','fail','signerr')), r
        assert int(r['end']) == int(r['up']) == 6, r
    print(prefix.name, len(rows), 'rays,', sum(int(r['count']) for r in rows), 'rank probes')
    with open(str(prefix)+'-roots.csv') as f:
        rows = csv.reader(f)
        next(rows)
        roots = [tuple(map(float,row)) for row in rows]
    assert [x[:3] for x in roots] == [(n,g,q) for g,q in expected for n in range(6)]
    for x in roots:
        assert x[-1] and all(map(math.isfinite,x)) and x[11] > 0
        assert abs(x[6]) < 1e-13 and x[7] < 1e-10 and x[8] < 1e-6
    print('  accepted',len(roots),'max |angle|, relative K, midpoint mismatch',
          *['%.6g' % max(abs(x[i]) for x in roots) for i in (6,7,8)])
    print('  K range %.8g to %.8g' % (min(x[5] for x in roots), max(x[5] for x in roots)))
    return roots


class Stationary:
    def __init__(self,exe):
        self.p = subprocess.Popen([exe,'gradient'],stdin=-1,stdout=-1,text=True)

    def read(self,g,q,n):
        assert 0 < g < 1 and 0 < q < 1
        print(g,q,n,file=self.p.stdin,flush=True)
        y = tuple(map(float,self.p.stdout.readline().split(',')))
        assert len(y) == 13 and y[-1] and y[:3] == (n,g,q)
        return grad(y),y[5]

    def solve(self,g,q,n):
        # Finite differences are used only for the Newton step and as a check
        # against the analytically differentiated first derivatives.
        for i in range(12):
            (a,b),k = self.read(g,q,n)
            h = 1e-6
            (l,m),kl = self.read(g-h,q,n)
            (r,s),kr = self.read(g+h,q,n)
            A,B = (r-l)/(2*h),(s-m)/(2*h)
            assert abs(a-g*(1-g)*(math.log(kr)-math.log(kl))/(2*h)) < 1e-8
            (l,m),kl = self.read(g,q-h,n)
            (r,s),kr = self.read(g,q+h,n)
            C,D = (r-l)/(2*h),(s-m)/(2*h)
            assert abs(b-q*(1-q)*(math.log(kr)-math.log(kl))/(2*h)) < 1e-8
            det = A*D-B*C
            if abs(a)+abs(b)<1e-13:
                assert det > 0 and A < 0 and D < 0
                return g,q,k,det,i
            g,q = g-(D*a-C*b)/det,q-(A*b-B*a)/det
        raise ArithmeticError('Newton failed')

    def close(self):
        self.p.stdin.close()
        assert self.p.wait() == 0


def analyze(first,second,exe):
    print('Largest relative K and absolute logit-gradient discrepancies',
          '%.6g' % max(abs(x[5]-y[5])/x[5] for x,y in zip(first,second)),
          '%.6g' % max(max(abs(a-b) for a,b in zip(grad(x),grad(y))) for x,y in zip(first,second)))
    G,Q = grid()
    solver = Stationary(exe)
    for n in range(6):
        X = [x for x in first if x[0] == n]
        Y = [x for x in second if x[0] == n]
        P = {(x[1],x[2]):grad(x) for x in X}
        candidates = []
        for g,h in zip(G,G[1:]):
            for q,r in zip(Q,Q[1:]):
                corners = [P[z] for z in ((g,q),(g,r),(h,q),(h,r))]
                if all(min(v) <= 0 <= max(v) for v in zip(*corners)):
                    candidates.append(((g+h)/2,(q+r)/2))
        assert candidates
        weakest = min(X+Y, key=lambda x:diagnostics(x)[0])
        min_m = diagnostics(weakest)[0]
        min_t = min(diagnostics(x)[1] for x in X+Y)
        print('order %d, minimum margin %.9f at g=%.10g q=%.10g, minimum transversality %.9f' %
              (n,min_m,weakest[1],weakest[2],min_t))
        assert min_t > 0 and min_m > 0
        print('  %d joint sign cells of %d' % (len(candidates),(len(G)-1)*(len(Q)-1)))
        for g,q in candidates:
            u,v,k,det,steps = solver.solve(g,q,n)
            print('  start %.10g %.10g -> %.14f %.14f K=%.16g det=%.7g iterations=%d' %
                  (g,q,u,v,k,det,steps))
            c,d = CENTRES[n]
            assert abs(u-c)+abs(v-d) < 2e-12
    solver.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=8)
    parser.add_argument('--raw',type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    G,Q = grid()
    lines = ''.join(f'{g} {q}\n' for g in G for q in Q)
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        exe = out/'rays'
        subprocess.run(['c++','-O3','-std=c++17','-ffp-contract=off',
                        str(HERE/'rays.cpp'),'-o',str(exe)],check=True)
        if args.raw:
            out = args.raw
            out.mkdir(parents=True,exist_ok=True)
            if any(out.iterdir()):
                raise RuntimeError('Specify an empty output directory')
        runs = []
        for mode,mesh in enumerate((384,192)):
            prefix = out/f'cut{10+2*mode}'
            subprocess.run([exe,str(mesh),str(args.jobs),str(prefix),str(mode)],
                           input=lines,text=True,check=True)
            runs.append(load(prefix))
        analyze(*runs,exe)


if __name__ == '__main__':
    main()
