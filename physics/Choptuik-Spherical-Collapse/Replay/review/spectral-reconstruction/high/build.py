"""Rebuild the all-phase optical source proof. No saved results are inputs."""
import argparse
from hashlib import sha256
from itertools import chain
import json
import multiprocessing
from pathlib import Path
import sys

import flint
from flint import arb, ctx
import optics
import radial

COLUMNS = ('NQ', 'L2_to_H', 'H_to_H', 'signed_high', 'clock_floor', 'J_floor')
LIMITS = ('0.085351774', '140.849448102', '172.504639202', '0.011927694',
          '0.247096914', '0.352452295')
DIGITS = 15
UNITS = 10**DIGITS
PHASES, RADII, BITS = 4096, 2048, 160


def units(x, lower=False):
    radial.require(x.is_finite(), 'nonfinite value')
    y = x*UNITS
    q = y.lower().floor() if lower else y.upper().ceil()
    return int(q.unique_fmpz())


def decimal(num):
    radial.require(num>=0, 'negative rounded bound')
    w,b = divmod(num, UNITS)
    return f'{w}.{b:0{DIGITS}d}'


def check(rows, nt):
    radial.require([row[0] for row in rows] == list(range(nt)), 'missing or repeated slab')
    radial.require(all(len(row)==1+len(COLUMNS) and all(type(x) is int and x>=0 for x in row)
                       for row in rows), 'malformed slab')
    answer, extrema = {}, {}
    for j, key in enumerate(COLUMNS):
        lower = j>=4
        pick = min if lower else max
        val, i = pick((row[j+1],row[0]) for row in rows)
        compare = arb(LIMITS[j])
        got = arb(val)/UNITS
        radial.require(got>compare if lower else got<compare, f'{key} bound {decimal(val)}')
        answer[key] = decimal(val)
        extrema[key] = i
    return answer, extrema


def batch(indices):
    mesh,a,b = SHARED
    A,B = a.project(indices), b.project(indices)
    result = []
    for i,index in enumerate(indices):
        vals = optics.norm(mesh,mesh.nu-a.clock(A,i),list(a.jets(A,i)),list(b.jets(B,i)))
        result.append([index]+[units(x,j>=4) for j,x in enumerate(vals)])
    return result


def run(out, jobs, nt=PHASES, nr=RADII, bits=BITS):
    global SHARED
    radial.require(nt>0 and nt%1024==0 and nr>=128 and bits>=128 and jobs>0, 'grid or jobs')
    ctx.prec = bits
    ctx.threads = 1
    nu, fields = radial.fields()
    kappas = radial.hardy_grid(nr)
    mesh = optics.Mesh(nu,nr,kappas)
    basis = radial.radial_matrix(nr,mesh.log2)
    a,b = [radial.Bundle(f,nu,mesh.log2,basis,nt,nr) for f in fields]
    del basis
    SHARED = mesh,a,b
    blocks = [range(j,min(nt,j+16)) for j in range(0,nt,16)]
    print(f'Computing {nt} x {nr} closed cells at {bits} bits with {jobs} workers',flush=True)
    if jobs == 1:
        rows = list(chain.from_iterable(map(batch,blocks)))
    else:
        with multiprocessing.get_context('fork').Pool(jobs) as pool:
            rows = []
            for block in pool.imap(batch,blocks):
                rows.extend(block)
                if len(rows)%512 == 0:
                    print(f'Enclosed phases {len(rows)} / {nt}',flush=True)
    bounds, extrema = check(rows, nt)
    profile = []
    size = nt//1024
    scale = UNITS//10**6
    for start in range(0,nt,size):
        top = max(row[1] for row in rows[start:start+size])
        profile.append((top+scale-1)//scale)

    out.mkdir(exist_ok=True,parents=True)
    ledger = ','.join(('phase',*COLUMNS))+'\n'
    ledger += ''.join(','.join([str(row[0]),*map(decimal,row[1:])])+'\n' for row in rows)
    projection = 'cell,kappa\n'+''.join(f'{i},{decimal(units(x))}\n' for i,x in enumerate(kappas))
    def record(name,text):
        data = text.encode('ascii')
        (out/name).write_bytes(data)
        return sha256(data).hexdigest()

    hashes = {'phase.csv':record('phase.csv',ledger),
              'hardy.csv':record('hardy.csv',projection),
              'profile.json':record('profile.json',json.dumps(profile,separators=(',',':'))+'\n')}
    charges = [[str((e*(10**40)).upper().ceil().unique_fmpz()) for e in f[1]] for f in fields]
    gap = nu/2 + arb('0.045') - arb(bounds['NQ'])
    radial.require(gap>arb('0.0438'), 'dilation reserve')
    report = {
        'status':'PASS_CONDITIONAL',
        'assumes':['RT reference plus weighted and scalar 2^-277 correction and exact parity',
                   'optical linearization and variable identifications', 'Python and FLINT/Arb enclosure semantics'],
        'reference_sha256':radial.DIGEST,
        'versions':{'python':sys.version.split()[0],'python_flint':flint.__version__,
                    'flint':flint.__FLINT_VERSION__},
        'precision':bits, 'hardy_bits':640, 'phase_cells':nt, 'radial_cells':nr, 'rectangles':nt*nr,
        'retained_maxima':[radial.M,radial.N], 'q2_q4_ray_tail_units_1e-40':charges,
        'bounds':bounds, 'zero_based_extremal_phase':extrema,
        'comparison_limits':dict(zip(COLUMNS,LIMITS)),
        'dilation_gap_floor':decimal(units(gap,True)),
        'profile_units':'millionths of high norm, 1024 equal phase sectors', 'sha256':hashes
    }
    record('certificate.json',json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(report['status'],bounds,flush=True)
    return report


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--out',type=Path,required=True)
    arg.add_argument('--jobs',type=int,default=1)
    arg.add_argument('--phases',type=int,default=PHASES)
    arg.add_argument('--radial',type=int,default=RADII)
    arg.add_argument('--bits',type=int,default=BITS)
    args = arg.parse_args()
    run(args.out,args.jobs,args.phases,args.radial,args.bits)
