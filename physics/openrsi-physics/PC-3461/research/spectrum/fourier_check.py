"""Low eigenvalues, same-spin comparisons and numerical consistency tests."""
import csv
from functools import lru_cache
from multiprocessing import Pool

import numpy as np
from backgrounds import HERE, CASES, load, kerr
from fourier import spectrum
from weyl import homogeneous

# Labels of the two samples defining each numerical crossing.
BRACKETS = [
    ('n0_s0.09096_N80','n0_s0.09097_N80',0),
    ('n1_-5.63182_N64','n1_-5.63180_N64',0),
    ('n1_3.61866_N80','n1_3.61868_N80',2),
    ('n1_10.4288_N80','n1_10.4289_N80',1),
]
EXAMPLES = ['n0_1','n0_s0.12_N80','n1_-6_N80','n1_4_N80','n1_12_N80']


@lru_cache(maxsize=64)
def background(name):
    filename = ('profiles.json' if '_N' not in name else
                'audit_profiles.json' if name.startswith('n1_-') else
                'fourier_profiles.json')
    return load(name,HERE / filename)


def checks():
    errors = []
    def compare(v,w):
        errors.append(np.max(np.abs(v[:8]-w[:8])))
    for name in ('n0_0','n1_0'):
        bg = background(name)
        for a in range(5):
            # The neutral sector starts at total angular momentum |a|.
            exact = np.sort(np.concatenate([homogeneous(bg['m'],j) for j in range(a,12)]))
            compare(spectrum(bg,a,-a)[0],exact)
        for a,b in ((2,0),(3,0),(4,0)):
            # With a+b fixed, lowering |a-b|/2 admits extra low-spin
            # representations. The old levels must occur in the larger list.
            old = spectrum(bg,a,b)[0][:8]
            new = spectrum(bg,a-1,b+1)[0][:16]
            matches = np.argmin(abs(old[:,None]-new),axis=1)
            assert len(set(matches))==len(old)
            compare(old,new[matches])
    for a,b in ((0,0),(1,-1),(1,2),(3,-2),(4,4)):
        v = spectrum(background('n0_1'),a,b)[0]
        compare(v,spectrum(background('n0_1'),-a,-b)[0])
        compare(v,spectrum(background('n0_-1'),b,a)[0])
    print('Max homogeneous, conjugation and reflection discrepancy',max(errors))
    assert max(errors)<2.e-10
    differences = []
    for name,*_ in CASES:
        low = load(name,HERE/'profiles32.json')
        first = spectrum(low,0,0,20)[0][:8]
        second = spectrum(background(name),0,0,20)[0][:8]
        differences.append(np.max(np.abs(first-second)))
    print('Max change from background degree 32 to 48',max(differences))
    assert max(differences)<1.e-9


def sample(task):
    name,a,b,degree,nq = task
    bg = background(name)
    matched = kerr(bg['m'],bg['z'])
    val, k, skew = spectrum(bg,a,b,degree,nq)
    ref, k_ref, skew_ref = spectrum(matched,a,b,degree,nq)
    if a == -b and (bg['n'] == 1 or not a):
        assert abs(k)+abs(k_ref)<1.e-13
    return dict(profile=name,n=bg['n'],tau=bg['tau'],slope=bg['slope'],a=a,b=b,N=bg['N'],
                degree=degree,nq=nq,k_dot_m=k,kerr_k_dot_m=k_ref,
                skew=skew,kerr_skew=skew_ref,
                **{f'lambda{i+1}':v for i,v in enumerate(val[:8])},
                **{f'kerr{i+1}':v for i,v in enumerate(ref[:8])})


def grid():
    # One representative of every pair (a,b),(-a,-b) through 4.
    for name in EXAMPLES:
        for a in range(5):
            for b in range(0 if not a else -4,5):
                yield name,a,b,24,84


def curves():
    for i in range(-16,25):
        name = f'n1_{i/2:g}_N40' if i else 'n1_0'
        for a in range(5):
            yield name,a,-a,18,72
    for i in range(13):
        name = f'n0_s{i/100:g}_N48' if i else 'n0_1'
        yield name,0,0,22,76


def controls():
    for left,right,a in BRACKETS:
        for name in (left,right):
            for N in ((48,64) if name.endswith('64') else (48,64,80)):
                for degree,nq in ((16,64),(24,84),(32,104)):
                    yield name[:-2]+str(N),a,-a,degree,nq
    for name in EXAMPLES:
        for a,b in ((0,0),(2,-2),(1,-1),(1,0),(3,2),(4,-3),(4,4)):
            for degree,nq in ((16,64),(24,84),(32,104)):
                yield name,a,b,degree,nq


def write(pool,filename,tasks):
    rows = pool.map(sample, list(tasks))
    with (HERE / filename).open('w',newline='') as f:
        out = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    print(filename,len(rows),'max raw skew',max(max(r['skew'],r['kerr_skew']) for r in rows))
    return rows


def verify(rows):
    def pick(name,a,b,d):
        return next(r for r in rows if r['profile']==name and r['degree']==d and (r['a'],r['b'])==(a,b))
    for left,right,a in BRACKETS:
        pair = []
        for name in (left,right):
            r = pick(name,a,-a,32)
            difference = r['lambda1']+.25
            for d in (16,24,32):
                for profile in (name,name[:-2]+'48',name[:-2]+'64'):
                    q = pick(profile,a,-a,d)
                    assert (q['lambda1']+.25)*difference>0 and q['kerr1']>-.25
            pair.append((r['slope'] if r['n']==0 else r['tau'],difference))
        (x,f),(y,g) = pair
        assert f*g<0
        print(left,right,'gaps',f,g,'interpolation',x-f*(y-x)/(g-f))
    changes = []
    for r in rows:
        if r['degree']!=32:
            continue
        q = pick(r['profile'],r['a'],r['b'],24)
        changes.extend(abs(r[p+str(i)]-q[p+str(i)]) for p in ('lambda','kerr') for i in range(1,9))
    print('Max degree 24 to 32 change, first eight levels in control table',max(changes))
    assert max(changes)<1.e-7


if __name__=='__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=3)
    args = ap.parse_args()
    checks()
    with Pool(args.jobs) as pool:
        rows = write(pool,'fourier_controls.csv',controls())
        verify(rows)
        write(pool,'fourier_grid.csv',grid())
        write(pool,'fourier_curves.csv',curves())
