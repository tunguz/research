#!/usr/bin/env python3
"""Cabello five-input support search, exact filters, and official-format witness assembly."""
import argparse
import collections
from fractions import Fraction as Q
import importlib.util
import itertools
from math import comb
import json
from pathlib import Path

PROJECTIVE = Path(__file__).resolve().parents[1] / 'projective'


def union(items):
    result = 0
    for item in items:
        result |= item
    return result


def intersection(items, universe):
    result = universe
    for item in items:
        result &= item
    return result


def count(mask):
    return bin(mask).count('1')


def inner(a, b):
    return (sum(x*z+3*y*t for (x,y),(z,t) in zip(a,b)),
            sum(x*t-y*z for (x,y),(z,t) in zip(a,b)))


def norm(v):
    return inner(v, v)[0]


def overlap(a, b):
    x,y = inner(a,b)
    return x*x + 3*y*y


def gram_solve(matrix, rhs):
    """Solve a square rational system by ordinary elimination. None means singular."""
    n = len(rhs)
    rows = [[Q(x) for x in row] + [Q(y)] for row, y in zip(matrix, rhs)]
    for k in range(n):
        pivot = next((j for j in range(k,n) if rows[j][k]), None)
        if pivot is None:
            return None
        rows[k], rows[pivot] = rows[pivot], rows[k]
        p = rows[k][k]
        for j in range(k+1,n):
            if rows[j][k]:
                scale = rows[j][k] / p
                rows[j][k:] = [x-scale*y for x,y in zip(rows[j][k:],rows[k][k:])]
    sol = [Q(0)] * n
    for i in reversed(range(n)):
        sol[i] = (rows[i][-1] - sum(rows[i][j]*sol[j] for j in range(i+1,n))) / rows[i][i]
    return sol


def exact_weights(vectors):
    """Orthogonally project I onto span of vv*, then test the exact squared residual."""
    diag = [norm(v) for v in vectors]
    G = [[overlap(v,w) for w in vectors] for v in vectors]
    q = gram_solve(G,diag)
    if q is None or any(w <= 0 for w in q):
        return None
    if sum(w*d for w,d in zip(q,diag)) != 3:
        return None
    return q


def official_entry(v, weight):
    return {'weight':[weight.numerator,weight.denominator],
            'vector':[a if b == 0 else [[a,0],[0,b]] for a,b in v]}


def write_new(path, data):
    with path.open('x', encoding='utf-8') as f:
        json.dump(data,f,indent=2)
        f.write('\n')


class Problem:
    def __init__(self, args):
        spec = importlib.util.spec_from_file_location('cabello_projective', args.audit)
        lib = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(lib)
        self.lib = lib
        self.alice, self.bob = lib.read_game(args.control)
        self.source = json.loads(args.control.read_bytes())
        self.words = list(itertools.product(*self.alice))
        self.universe = (1 << len(self.words)) - 1
        self.A = sorted(set().union(*self.alice))
        self.D = sorted({lib.perpendicular(a,b) for a,b in itertools.combinations(self.A,2)})
        self.picks = {a:sum(1<<i for i,w in enumerate(self.words) if a in w) for a in self.A}
        self.cache = {}
        self.original = [self.mask(B) for B in self.bob]
        self.private = union(m & ~union(self.original[:i]+self.original[i+1:])
                             for i,m in enumerate(self.original))

    def hit(self,v):
        if v not in self.cache:
            self.cache[v] = union(self.picks[a] for a in self.A if self.lib.orthogonal(a,v))
        return self.cache[v]

    def mask(self,vectors):
        return intersection((self.hit(v) for v in vectors),self.universe)

    def admit(self,T):
        return ([d for d in self.D if (self.hit(d)&T)==T],
                [a for a in self.A if (self.picks[a]&T)==T])

    def verify_setting(self,raw):
        if not raw:
            raise ValueError('Empty setting')
        vecs = []
        weights = []
        for effect in raw:
            v = tuple(self.lib.coordinate(z) for z in effect['vector'])
            if len(v)!=3 or any(type(c) is not int for p in v for c in p) or not norm(v):
                raise ValueError('Invalid vector')
            p,q = effect['weight']
            if type(p) is not int or type(q) is not int or p<=0 or q<=0:
                raise ValueError('Invalid rational weight')
            vecs.append(v)
            weights.append(Q(p,q))
        for i in range(3):
            for j in range(3):
                entries = [inner((v[j],),(v[i],)) for v in vecs]
                real = sum(w*x for w,(x,y) in zip(weights,entries))
                imag = sum(w*y for w,(x,y) in zip(weights,entries))
                if real != int(i==j) or imag:
                    raise ValueError('Weighted projectors do not sum to I')
        return self.mask(vecs)


def merge_test(p):
    counts = collections.Counter()
    for i,j in itertools.combinations(range(9),2):
        required = p.universe ^ union(m for k,m in enumerate(p.original) if k not in (i,j))
        rays,planes = p.admit(required)
        if planes or len(rays)>1:
            raise AssertionError('Unexpected support type')
        counts[count(required),len(rays),len(planes)] += 1
    return [{'residual_words':w,'permitted_special_rays':r,'permitted_full_planes':s,
             'omission_pairs':num} for (w,r,s),num in sorted(counts.items())]


def four_census(p, example):
    ids = range(len(p.D))
    ov = [[overlap(v,w) for w in p.D] for v in p.D]
    hist = collections.Counter()
    private = collections.Counter()
    best = None
    best_size = -1
    attempted = 0
    for i,j,k,l in itertools.combinations(ids,4):
        a,b,c = ov[i][j],ov[i][k],ov[i][l]
        d,e,f = ov[j][k],ov[j][l],ov[k][l]
        if a*f != b*e or a*f != c*d:
            continue
        if a*f==0 and min(a+b+c, a+d+e, b+d+f, c+e+f)!=0:
            continue
        attempted += 1
        vs = [p.D[v] for v in (i,j,k,l)]
        weights = exact_weights(vs)
        if weights is None:
            continue
        mask = p.mask(vs)
        hist[count(mask)] += 1
        private[count(mask&p.private)] += 1
        if count(mask)>best_size:
            best_size = count(mask)
            best = [official_entry(v,w) for v,w in zip(vs,weights)]
    if best is not None and example:
        assert count(p.verify_setting(best))==best_size
        write_new(example,best)
    return {'distinct_ray_quartets':comb(len(p.D),4),'gram_prefilter_survivors':attempted,
            'positive_complete_frames':sum(hist.values()), 'excluded_word_histogram':dict(sorted(hist.items())),
            'excluded_private_word_histogram':dict(sorted(private.items()))}


def hermitian_coordinates(v):
    return [norm((z,)) for z in v] + [c for i,j in itertools.combinations(range(3),2)
                                      for c in inner((v[j],),(v[i],))]


def find_column(p, args):
    import numpy as np
    from scipy.optimize import linprog
    if args.original is not None:
        T = p.original[args.original]
    elif args.omit:
        T = p.universe ^ union(m for i,m in enumerate(p.original) if i not in args.omit)
    else:
        T = union(1<<int(s,3) for s in args.words)
    rays, planes = p.admit(T)
    extra = set()
    # In a common plane a-perp, any line is eligible. Generate exact candidate
    # orientations in it as perp(a,b) for small rational b, or read custom rays.
    if args.plane_search and planes:
        coeffs = [p.lib.ZERO,(1,0),(-1,0),(0,1),(1,1),(1,-1)]
        for b in itertools.product(coeffs,repeat=3):
            if not any(z != p.lib.ZERO for z in b):
                continue
            b = p.lib.canonical(b)
            extra.update(p.lib.perpendicular(a,b) for a in planes if a!=b)
    if args.rays:
        for raw in json.loads(args.rays.read_bytes()):
            if len(raw)!=3 or any(len(z)!=2 or any(type(c) is not int for c in z) for z in raw):
                raise ValueError('Expected three integer pairs per custom ray')
            v = p.lib.canonical(tuple(map(tuple,raw)))
            if p.hit(v)&T == T:
                extra.add(v)
    rays = sorted(set(rays)|extra)
    summary = {'required_words':count(T),'continuous_planes':len(planes),'finite_rays_tested':len(rays)}
    if len(rays)<3:
        return dict(summary,status='no spanning frame in the enumerated dictionary')
    coords = np.asarray([hermitian_coordinates(v) for v in rays],dtype=float).T
    traces = np.array([norm(v) for v in rays],dtype=float)
    # Changing the cost selects other basic feasible solutions. The exact check
    # below removes all dependence of a successful result on solver tolerances.
    result = linprog(np.random.default_rng(args.seed).uniform(size=len(rays)),
                     A_eq=coords/traces,b_eq=[1,1,1,0,0,0,0,0,0], bounds=(0,None),method='highs')
    if not result.success:
        return dict(summary,status='LP found no frame; no exact impossibility claim',solver_status=result.message)
    for tol in (1e-8,1e-11,1e-6,1e-4):
        basic=[v for v,x in zip(rays,result.x) if x>tol]
        if not basic:
            continue
        weights=exact_weights(basic)
        if weights is None:
            continue
        setting=[official_entry(v,w) for v,w in zip(basic,weights)]
        cut=p.verify_setting(setting)
        if cut & T != T:
            raise ValueError('Rational reconstruction lost a requested exclusion')
        if args.output:
            write_new(args.output,setting)
        return dict(summary,status='exact complete measurement',outcomes=len(setting),
                    excluded_words=count(cut),excluded_private_words=count(cut&p.private))
    return dict(summary,status='floating feasible; exact frame reconstruction did not succeed')


def assemble(p, args):
    if len(set(args.keep))!=len(args.keep):
        raise ValueError('Duplicate original setting index')
    bob=[p.source['bob'][i] for i in args.keep] + [json.loads(f.read_bytes()) for f in args.add]
    if len(bob)!=args.count:
        raise ValueError('Unexpected setting count')
    masks=[p.verify_setting(b) for b in bob]
    remaining=p.universe ^ union(masks)
    summary={'settings':len(bob),'pairs':len(p.alice)*len(bob),'surviving_classical_words':count(remaining)}
    if remaining:
        i=(remaining & -remaining).bit_length()-1
        s = p.words[i]
        return dict(summary,status='classical response exists',
                    first_surviving_alice_response=[b.index(v) for b,v in zip(p.alice,s)])
    game=dict(p.source,bob=bob)
    if args.output:
        write_new(args.output,game)
    return dict(summary,status='exact fixed-state perfect support game; official replay pending')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--control',type=Path,default=PROJECTIVE/'control-game.json')
    parser.add_argument('--audit',type=Path,default=PROJECTIVE/'verify.py')
    commands=parser.add_subparsers(dest='cmd',required=True)
    commands.add_parser('merge-test',help='rule out replacing two reference settings by one arbitrary POVM')
    four=commands.add_parser('four-census',help='complete exact finite four-ray POVM census on the 69 special rays')
    four.add_argument('--example',type=Path,help='write one nonprojective measurement to a new file')
    fit=commands.add_parser('fit',help='search for a complete rank-one POVM excluding specific Alice words')
    choice=fit.add_mutually_exclusive_group(required=True)
    choice.add_argument('--original',type=int,choices=range(9),help='exclude every word killed by this original setting')
    choice.add_argument('--omit',nargs='+',type=int,choices=range(9),help='exclude all words surviving the other originals')
    choice.add_argument('--words',nargs='+',help='five ternary digits per Alice assignment, in control game order')
    fit.add_argument('--rays',type=Path,help='extra custom complex ray triples written as [[a,b],...] in Q(i sqrt 3)')
    fit.add_argument('--plane-search',action='store_true',help='augment common planes with additional exact orientations')
    fit.add_argument('--seed',type=int,default=0)
    fit.add_argument('--output',type=Path,help='new JSON file for an exact setting')
    assemble_parser=commands.add_parser('assemble',help='verify a proposed list of Bob POVMs, export official-format game')
    assemble_parser.add_argument('--keep',nargs='*',type=int,choices=range(9),default=[])
    assemble_parser.add_argument('--add',nargs='*',type=Path,default=[])
    assemble_parser.add_argument('--count',type=int,default=8)
    assemble_parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.cmd=='fit' and args.words and any(len(s)!=5 or set(s)-{'0','1','2'} for s in args.words):
        parser.error('each word must consist of five ternary digits')
    if not __debug__:
        parser.error('run with Python assertions enabled')
    p=Problem(args)
    if args.cmd=='merge-test':
        result=merge_test(p)
    elif args.cmd=='four-census':
        result=four_census(p,args.example)
    elif args.cmd=='fit':
        result=find_column(p,args)
    else:
        result=assemble(p,args)
    print(json.dumps(result,indent=2))
    if args.cmd == "assemble" and result["surviving_classical_words"]:
        return 1
    if args.cmd == "fit" and result["status"] != "exact complete measurement":
        return 1
    return 0


if __name__=='__main__':
    raise SystemExit(main())
