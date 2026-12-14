"""Create the exploratory PC-3461 shooting atlas. Python standard library and C++17."""
import argparse
import ast
from collections import Counter, defaultdict
import csv
from gzip import GzipFile
from pathlib import Path
import re
import subprocess
import tempfile
from census_view import build

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PEAKS = {1: .0384916351357525703664, 3: .04276568038184674045188,
         5: .04352436523278948661311}
COMMON = [.0001, .0003, .001, .002, .004, .006, .008, .010, .012, .014, .016,
          .018, .020, .022, .024, .026, .028, .030, .032, .034, .036, .038,
          .039, .040, .041, .042, .043, .0434, .0436, .04389]


def seed(n):
    d = n * (n + 7)
    m = (d + 6) / (3*d + 28)
    return m, 8*m**3*(1-m)**2*(1-2*m)


def design():
    # Include three probes in the narrow intervals above odd resonances.
    levels = {k: set() for k in COMMON}
    for n in range(6):
        m, k = seed(n)
        levels[.999*k] = {m + i/1000 for i in range(-18, 19)}
        if n in PEAKS:
            levels[(k+PEAKS[n])/2] = {m+i/10000 for i in range(-15, 61)}
    base = {i/200 for i in range(1, 200)}
    for j in range(8, 23):
        base |= {2.**(-j), 1-2.**(-j)}
    return [(K,g) for K, extra in sorted(levels.items()) for g in sorted(base | extra)]


def check(exe, data):
    inp = ''.join(f'{g} {p} {K}\n' for g,p,K in data)
    raw = subprocess.check_output([exe,'check'], input=inp, text=True)
    rows = [tuple(map(float,line.split())) for line in raw.splitlines()]
    assert len(rows) == len(data)
    return rows


def controls(exe):
    inputs, orders = [], []
    src = (BASE/'shot_examples.py').read_text()
    for name in ('CASES', 'AXIS_CASES'):
        rows = ast.literal_eval(re.search(r'\n'+name+r' = (\[[^\]]*\])',src)[1])
        for n,a,b,*_ in rows:
            g,d=map(float, (a,b) if name=='AXIS_CASES' else (b,a))
            p=2*g*(1-g)
            inputs.append((g,p,2*g*p*(d+2*(1-g)*(p-g))))
            orders.append(n)
    for n in range(6):
        g,k=seed(n)
        inputs.append((g,2*g*(1-g),k))
        orders.append(n)
    rows=check(exe, inputs)
    assert len(rows)==16
    for n,row in zip(orders,rows):
        assert row[0]==n and row[1]==n+1 and row[-1]==1, (n,row)
    print('Controls: 10 existing non-affine bracket centres and 6 homogeneous seeds')
    print('Max control phase error %.4g radians'%max(abs(row[4]) for row in rows))


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--mesh',type=int,default=1152)
    ap.add_argument('--jobs',type=int,default=6)
    ap.add_argument('--out',type=Path,default=HERE)
    ap.add_argument('--compiler',default='c++')
    args=ap.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as work:
        tmp=Path(work)
        exe=tmp/'census'
        subprocess.run([args.compiler,'-std=c++17','-O3','-pthread','-ffp-contract=off',
                        HERE/'census.cpp','-o',exe],check=True)
        controls(exe)
        grid=design()
        inp=''.join(f'{K} {g}\n' for K,g in grid)
        subprocess.run([exe,str(args.mesh),str(args.jobs),tmp/'census'],
                       input=inp,text=True,check=True)
        lines=read(tmp/'census_lines.csv')
        roots=read(tmp/'census_roots.csv')
        print('Total lines, excluded by bounds, shots, unresolved, coarse crossings, fine crossings, accepted')
        print(len(grid), len(grid)-len(lines),
              *(sum(int(z[a]) for z in lines) for a in ('probes','unresolved','coarse_crossings')),
              len(roots),sum(int(z['accepted']) for z in roots))
        for name in ('lines','roots'):
            filename=f'census_{name}.csv.gz'
            with GzipFile(args.out/filename,'wb',mtime=0) as f:
                f.write((tmp/filename[:-3]).read_bytes())
        analyse(exe,args.out,lines,roots)
        build(args.out)


def analyse(exe,out,lines,roots):
    good=[z for z in roots if int(z['accepted'])]
    print('Observed multiplicity on occupied (K,g,n) lines')
    counts=Counter((z['K'],z['g'],z['n']) for z in good)
    print(sorted(Counter(counts.values()).items()))
    by_line=defaultdict(list)
    for z in good:
        by_line[z['K'],z['g'],z['n']].append((float(z['p']),int(z['initial_sign'])))
    print('Signs in increasing p order', sorted(Counter(
        tuple(sign for _,sign in sorted(points)) for points in by_line.values()).items()))
    print('Max absolute phase error, relative K discrepancy')
    print(*(max(abs(float(z[key])) for z in good) for key in ('phase_rad','K_rel')))
    groups=defaultdict(list)
    for z in roots:
        groups[(float(z['K']), int(z['n']))].append(z)
    summary=[]
    for K in sorted(set(float(z['K']) for z in lines)):
        for n in range(6):
            allrows=groups[K,n]
            yes=[z for z in allrows if int(z['accepted'])]
            gs=[float(z['g']) for z in yes]
            pos=sum(int(z['initial_sign'])==1 for z in yes)
            summary.append([K,n,len(allrows),len(yes),pos,len(yes)-pos,
                            min(gs,default=''),max(gs,default=''),
                            max(Counter(gs).values(),default=0)])
    with (out/'census_levels.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['K','n','crossings','accepted','positive','negative',
                    'g_min_sample','g_max_sample','max_multiplicity'])
        w.writerows(summary)
    print('n   accepted   positive   negative   failed   observed levels')
    for n in range(6):
        ss=[z for z in summary if z[1]==n]
        print(n,*(sum(z[i] for z in ss) for i in (3,4,5)),
              sum(z[2]-z[3] for z in ss),sum(z[3]>0 for z in ss))
    print('First pass, polished, max midpoint L1',
          sum(int(z['binary_ok']) for z in roots),
          sum(int(z['polished']) for z in roots),max(float(z['mid_L1']) for z in good))
    # Higher-degree time integrator, shifted terminal cut and reversed-axis check.
    sample=good[::17]
    def triples(a,b):
        return [(z[a],z[b],z['K']) for z in sample]
    def valid(row,z):
        return row[-1] and row[0]==int(z['n']) and row[1]==int(z['n'])+1
    for a,b in [('g','p'),('g_right','p_right')]:
        samples = triples(a,b)
        extras = [('0' if a=='g' else z['g_right_low'],z[b+'_low']) for z in sample]
        inp = ''.join(f'{g} {p} {K} {dg} {dp}\n'
                      for (g,p,K),(dg,dp) in zip(samples,extras))
        replay = subprocess.check_output([exe,'replay'], input=inp, text=True)
        rows = [tuple(map(float,line.split())) for line in replay.splitlines()]
        assert len(rows)==len(sample)
        ok=[(r,z) for r,z in zip(rows,sample) if valid(r,z)]
        print('Secondary test from',a,'passed',len(ok),'/',len(sample))
        if a=='g_right':
            failed=[(r,z) for r,z in zip(rows,sample) if not valid(r,z)]
            with (out/'census_reverse.csv').open('w',newline='') as f:
                report=csv.writer(f,lineterminator='\n')
                report.writerow(['K','g','n','p','phase_reverse','K_rel_reverse'])
                for r,z in failed:
                    report.writerow([z['K'],z['g'],z['n'],z['p'],r[4],r[5]])
            print('Failures by order',sorted(Counter(z['n'] for _,z in failed).items()))
            print('Failures by K',sorted(Counter(float(z['K']) for _,z in failed).items()))
            print('All reversed shots, order discrepancies',
                  sum(r[0]!=int(z['n']) or r[1]!=int(z['n'])+1 for r,z in zip(rows,sample)))
            err=max(max(abs(r[2]-float(z['g'])),abs(r[3]-float(z['p']))) for r,z in zip(rows,sample))
            print('Max recovered axis discrepancy %.4g'%err)
            print('Reverse max phase error, relative K discrepancy',
                  max(abs(r[4]) for r in rows),max(abs(r[5]) for r in rows))


if __name__=='__main__':
    main()
