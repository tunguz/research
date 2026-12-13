"""16-block amplitude model. Use the same equations for Q(i) replay and QF_NRA."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

from signs import phase_conflict, I, GROUPS


def conj(a):
    return a[0],-a[1]


def mul(a,b):
    x,y = a
    u,v = b
    return x*u-y*v, x*v+y*u


def norm(a):
    return a[0]*a[0]+a[1]*a[1]


def dot(a,b):
    z = [mul(x,conj(y)) for x,y in zip(a,b)]
    return sum(r for r,_ in z),sum(i for _,i in z)


def rational(x):
    if type(x) not in (int,str):
        raise ValueError('use integer or rational string coefficients')
    return Q(x)


def check(cond,what):
    if not cond:
        raise ValueError(what)


def equations(data, *, game=True, solver=None):
    """When solver is None, check a fully specified table and its kernel vectors."""
    symbolic = solver is not None
    if symbolic:
        import z3
    def fixed(x):
        q = rational(x)
        return z3.RealVal(str(q)) if symbolic else q

    def scalar(name,value=None):
        if value is None:
            check(symbolic,'missing coefficient '+name)
            return z3.Real(name)
        return fixed(value)

    def require(cond,what):
        if symbolic:
            solver.add(cond)
        else:
            check(cond,what)

    def some(values):
        return z3.Or(*values) if symbolic else any(values)

    def every(values):
        return z3.And(*values) if symbolic else all(values)

    def match(z,w,tag):
        for a,b in zip(z,w):
            require(a==b,tag)

    check(isinstance(data,dict) and
          set(data)<=set('rows scale table d e alice bob'.split()),'unknown field')
    rows = data.get('rows',['?'*16]*16)
    check(len(rows)==16 and all(type(r)==str and len(r)==16 and
                              set(r)<=set('01?') for r in rows),'invalid support')
    table = data.get('table',[[None]*16 for _ in I])
    check(len(table)==16 and all(len(r)==16 for r in table),'table shape')
    scale = fixed(data.get('scale',1))
    require(scale>0,'normalization')
    K = []
    for i in I:
        line = []
        for j in I:
            entry = table[i][j]
            if entry is None:
                entry = [0,0] if rows[i][j]=='0' else [None,None]
            check(isinstance(entry,list) and len(entry)==2,'invalid cell')
            z = tuple(scalar(f'k_{i}_{j}_{h}',v) for h,v in enumerate(entry))
            if rows[i][j]=='0':
                match(z,(0,0),'zero entry')
            elif rows[i][j]=='1':
                require(norm(z)>0,'positive entry')
            line.append(z)
        K.append(line)

    # The kernel gauge is shared by all four blocks of a strip.
    for key,party,M in [('d','alice',K),('e','bob',list(zip(*K)))]:
        vals = data.get(key,[None]*16)
        traces = data.get(party,[None]*16)
        check(len(vals)==len(traces)==16,'expected 16 coefficients')
        d = [scalar(f'{key}_{i}',v) for i,v in enumerate(vals)]
        for g in GROUPS:
            require(sum(d[i]*d[i] for i in g)==1,'unit kernel')
            for i in g:
                require(d[i]>=0,'kernel sign')
                t = 1-d[i]*d[i]
                require(t>0,'positive physical weight')
                if traces[i] is not None:
                    require(t==fixed(traces[i]),'physical weight')
            for j in I:
                for h in range(2):
                    require(sum(d[i]*M[i][j][h] for i in g)==0,'common kernel')

    grams = []
    real_blocks = []
    if game:
        for x,y in product(GROUPS,repeat=2):
            # Common block phase in the chosen simultaneous gauge.
            squares = [mul(K[i][j],K[i][j]) for i,j in product(x,y)]
            total = tuple(sum(t[h] for t in squares) for h in range(2))
            real_blocks.append(norm(total)==scale*scale)
        count = sum(z3.If(b,1,0) if symbolic else int(b) for b in real_blocks)
        require(count<=8,'too many real blocks')
        doubles = [[],[]]
        arrows = []
    for name,M in [('row',K),('column',list(zip(*K)))]:
        R = {}
        for i in I:
            for k in range(i,16):
                products = [dot([M[i][j] for j in g],[M[k][j] for j in g])
                            for g in GROUPS]
                z = products[0]
                R[i,k],R[k,i] = z,conj(z)
                for w in products[1:]:
                    match(z,w,f'{name} Gram {i},{k}')
        for g in GROUPS:
            require(sum(R[i,i][0] for i in g)==scale,'block norm')
        for i in I:
            require(R[i,i][0]>0,'positive marginal')
        if game:
            hit = [[norm(z)==0 for z in row] for row in M]
            for i,k in combinations(I,2):
                # Some common compatible reply, across all four groups.
                require(some([every([z3.Not(hit[i][j]),z3.Not(hit[k][j])]) if symbolic
                              else not (hit[i][j] or hit[k][j]) for j in I]),
                        'two-plane obstruction')
                require(norm(R[i,k])<R[i,i][0]*R[k,k][0],'parallel answers')
            for row in hit:
                require(sum(z3.If(z,1,0) if symbolic else int(z)
                            for z in row)>=2,'two hits')
            for x,y in product(range(4),repeat=2):
                for i in GROUPS[x]:
                    degree = sum(z3.If(hit[i][j],1,0) if symbolic else int(hit[i][j])
                                 for j in GROUPS[y])
                    arrows.append(degree==3)
                    doubles[len(grams)].append((4*x+y if not grams else 4*y+x,degree==2))
            # Every word must be blocked at some opposite input.
            for w in product(*GROUPS):
                require(some([every([some([hit[i][j] for i in w])
                                     for j in g]) for g in GROUPS]),'unblocked word')
        grams.append(R)

    # The kernels imply rank at most three. The third symmetric polynomial
    # of the first block Gram certifies the reverse inequality.
    R = grams[0]
    g = GROUPS[0]
    tr2 = sum(norm(R[i,j]) for i,j in product(g,repeat=2))
    tr3 = sum(mul(mul(R[i,j],R[j,k]),R[k,i])[0] for i,j,k in product(g,repeat=3))
    require(scale**3 - 3*scale*tr2 + 2*tr3 > 0,'rank three')
    if game:
        full = doubles[0]+doubles[1]
        blocks = [some([b for i,b in full if i==j]) for j in I]
        def number(bools):
            return sum(z3.If(b,1,0) if symbolic else int(b) for b in bools)
        unforced = every([count<=5, number(blocks)>=7, number(b for i,b in full)>=26])
        require(some([some(arrows),unforced]),'unforced bounds')
        require(8000*(3*tr2-scale**2)<141*scale**2,'purity')
        require(sum(z3.If(norm(z)==0,1,0) if symbolic else int(norm(z)==0)
                    for row in K for z in row)>=45,'total hits')
    return K


def build(data,game=True):
    import z3
    solver = z3.SolverFor('QF_NRA')
    equations(data,game=game,solver=solver)
    if phase_conflict(data.get('rows',['?'*16]*16)):
        solver.add(False)  # independently proved consequence of the Gram equations
    return solver


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--realization-only',action='store_true')
    parser.add_argument('--exact-table',action='store_true')
    parser.add_argument('--export',type=Path)
    parser.add_argument('--timeout-ms',type=int,default=10000)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    game = not args.realization_only
    if args.exact_table:
        equations(data,game=game)
        print('PASS rational amplitude table')
    else:
        solver = build(data,game)
        if args.export:
            args.export.write_text(solver.to_smt2())
        solver.set(timeout=args.timeout_ms)
        print(solver.check())
