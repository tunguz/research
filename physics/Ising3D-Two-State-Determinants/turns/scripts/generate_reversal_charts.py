"""Build the four uniform reversal r=0 chart certificates.

Run with --check to verify the saved source files. The archives are only
inputs to generation. The proofs in Lean verify the complete substitutions
of the indicated rows and the resulting polynomial identities.
"""
import argparse
from pathlib import Path
import lzma
from flint import nmod_mat, nmod_mpoly_ctx

ROOT = Path(__file__).resolve().parents[2]
SOURCE = nmod_mpoly_ctx.get(tuple('abrdeghi'), 3)
a,b,r,d,e,g,h,i=SOURCE.gens()
ORDERS = (8,10,12,14,16,20,24,30)


def load():
    rows = {}
    path = ROOT / 'paper/reversal/supplement/certificates/walks.txt.xz'
    with lzma.open(path, 'rb') as f:
        for n in range(2,31,2):
            order,count = map(int, f.readline().split())
            assert n == order
            data = {}
            for _ in range(count):
                line = f.readline()
                if n not in ORDERS:
                    continue
                *exps,c = map(int,line.split())
                if c%3:
                    power = 3 if n%6 == 0 else 1
                    assert len(exps)==8 and all(x%power==0 for x in exps)
                    data[tuple(x//power for x in exps)] = c%3
            if n in ORDERS:
                rows[n] = SOURCE.from_dict(data)
    return rows


def pivots(mat):
    mat,rk = mat.rref()
    cols = []
    j = 0
    for t in range(rk):
        while not mat[t,j]:
            j+=1
        cols.append(j)
        j+=1
    return cols


def chart(R,s,bc):
    b0, e0 = (1,e) if bc else (0,1)
    v = [SOURCE.constant(1)*x for x in (a,b0,0,d,e0,g,s*e0,b0**2+e0)]
    return {n:R[n].compose(*v) for n in [12,8,10,24,30,14,16,20]}


def mons(deg):
    return [(x,y,z) for x in range(deg+1) for y in range(deg+1-x)
            for z in range(deg+1-x-y)]


def solve(F,bc,s):
    # With b=1, the degree-12 row eliminates d linearly. With e=1 all
    # polynomials involve a only through a². In each case three variables
    # remain, and a small Macaulay calculation gives an identity for 1.
    arg = list(SOURCE.gens())
    if bc:
        arg[3] = F[12] + d
    def mon(v):
        assert bc or v[0]%2==0
        return (int(v[0])//(1 if bc else 2),int(v[4 if bc else 3]),int(v[5]))
    ps = {n:p.compose(*arg) for n,p in F.items()}
    data = {n:{mon(m):int(c) for m,c in p.to_dict().items()} for n,p in ps.items() if p}
    t = 17 if bc else (8 if s==1 else 10)
    cols = {m:j for j,m in enumerate(mons(t))}
    rows = [(n,m) for n,p in data.items() for m in mons(t-max(sum(k) for k in p))]
    M = nmod_mat(len(rows),len(cols),3)
    for j,(n,(x,y,z)) in enumerate(rows):
        for (X,Y,Z),c in data[n].items():
            M[j,cols[x+X,y+Y,z+Z]]=c
    sel = pivots(M.transpose())
    ind = pivots(M)
    size = len(sel)
    S = nmod_mat(size,size,3)
    for i,u in enumerate(sel):
        for j,v in enumerate(ind):
            S[j,i] = M[u,v]
    rhs = nmod_mat(size,1,3)
    rhs[ind.index(0),0] = 1
    c = S.solve(rhs)
    W = {j:SOURCE.constant(0) for j in F}
    for i,j in enumerate(sel):
        n,(x,y,z) = rows[j]
        W[n] += int(c[i,0])*a**(x if bc else 2*x)*(e if bc else d)**y*g**z
    total = sum(v*F[n] for n,v in W.items())
    if bc:
        W[12] = (1-total)//F[12]
    assert 1==sum(v*F[n] for n,v in W.items())
    return {n:v for n,v in W.items() if v}


def coded(p, n):
    # Keep nearby exponents together in the balanced radix sums on the
    # nonzero reversal chart. The order does not affect correctness.
    order = (6,5,4,1,0,2,3,7) if n in (14,16,20,22) else tuple(range(8))
    result=[]
    for m,c in sorted(p.to_dict().items(), key=lambda item: tuple(item[0][j] for j in order)):
        assert all(0<=int(x)<32 for x in m) and 0<int(c)<3
        result.append((int(c)<<40)+sum(int(x)<<(5*j) for j,x in enumerate(m)))
    return result


def table(n,p):
    words=coded(p,n)
    nums=[]
    for j in range(0,len(words),128):
        chunk=words[j:j+128]
        v=sum(x<<(42*k) for k,x in enumerate(chunk))
        nums.append(f'({len(chunk)},0x{v:x})')
    return f'def F{n} : List ℕ := traceRows [\n  '+',\n  '.join(nums)+']\n'


def terms(name,p):
    data=[]
    for m,c in sorted(p.to_dict().items()):
        assert all(m[k]==0 for k in (1,2,6,7))
        es=[int(m[k]) for k in (0,3,4,5)]
        assert all(x<64 for x in es)
        data.append(str((int(c)<<24)+sum(x<<(6*k) for k,x in enumerate(es))))
    chunks=[','.join(data[j:j+12]) for j in range(0,len(data),12)]
    return f'def {name} : Chain := terms [\n  '+',\n  '.join(chunks)+']\n'


def check_write(name,body,check):
    path=ROOT/f'turns/Turns/ReversalPolesChart{name}.lean'
    if check:
        assert path.read_text()==body, name
    else:
        if not path.exists() or path.read_text()!=body:
            path.write_text(body)
    print(name,len(body.encode()))


def generate(R,check):
    lines=['''import Turns.ReversalPolesChartCombine

/-!
The archived ternary rows used on the four r=0 charts.
Each 42-bit word encodes a term, with coordinate order a,b,r,d,e,g,h,i.
-/
namespace Turns.Reversal.Poles.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
''']
    lines.extend(table(n,R[n]) for n in ORDERS)
    lines.append('structure ArchiveRows (R : ℕ → Poly) : Prop where')
    lines.extend(f'  row{n} : row R {n} = polynomial F{n}' for n in ORDERS)
    lines.append('''
theorem base_eq {R : ℕ → Poly} (h : ArchiveRows R) :
    MvPolynomial.eval₂Hom MvPolynomial.C baseChart (row R 12) = MvPolynomial.X 5 ^ 2 := by
  change MvPolynomial.eval₂Hom MvPolynomial.C Chart.base.assign (row R 12) = _
  rw [h.row12, check .base F12 [term 0 0 0 2 1] (by decide +kernel)]
  simp [single_ev,evTerm,term]

end Turns.Reversal.Poles.Finite
''')
    check_write('Data','\n'.join(lines),check)
    for bc in [False,True]:
        for s in (1,-1):
            tag=('B' if bc else 'E')+('Plus' if s==1 else 'Minus')
            t='.'+tag[0].lower()+' '+('true' if s==1 else 'false')
            ps=chart(R,s,bc)
            W=solve(ps,bc,s)
            lines=[f'''import Turns.ReversalPolesChartData

/-! The {tag} chart identity on the ordinary reversal locus. -/
namespace Turns.Reversal.Poles.Finite.{tag}
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def t : Chart := {t}
''']
            for n,w in W.items():
                lines.extend((terms(f'G{n}',ps[n]),terms(f'W{n}',w)))
                lines.append(f'''private theorem step{n} {{R : ℕ → Poly}} (h : ArchiveRows R) :
    ev G{n} ∈ subIdeal R t.assign :=
  row_mem t F{n} G{n} ⟨by decide, by decide, by decide⟩ (by decide : {n} ≠ 18)
    h.row{n} (by decide +kernel)
''')
            lines.append('def rows : List (Chain × Chain) := [\n  '+',\n  '.join(f'(G{n},W{n})' for n in W)+']\n')
            lines.append('''private theorem checked : zero (witness rows) = true := by
  decide +kernel

theorem unit {R : ℕ → Poly} (h : ArchiveRows R) : 1 ∈ subIdeal R t.assign := by
  refine unit_mem _ rows ?_ checked
  intro z hz
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hz''')
            lines.append('  rcases hz with '+' | '.join('rfl' for _ in W))
            lines.extend(f'  · exact step{n} h' for n in W)
            lines.append(f'\nend Turns.Reversal.Poles.Finite.{tag}\n')
            check_write(tag,'\n'.join(lines),check)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    opt=parser.parse_args()
    generate(load(),opt.check)
