"""Generate the secondary-scale initial forms and the five small identities.

The two signed identities use rows through degree 22.  The zero case only
needs two additional cube roots, at 24 and 30.  All arithmetic certificates
are checked separately in Lean, including the cofactor products.
"""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from flint import nmod_mpoly_ctx

ROOT = Path(__file__).resolve().parents[2]
SUP = ROOT / "paper/reversal/supplement"
sys.path.insert(0, str(SUP))
from scripts import archive
from scripts.pressure import target
from scripts.onsager_reversal_jordan_three import write_poly

ORDERS = {0: (12,8,24,10,30,14,16,20,22), 1: (4,12,8,10,14,16,20,22)}
TARGETS = {0: (("E",6),("G",11),("D",11)), 1: (("Plus",15),), -1: (("Minus",14),)}
R = nmod_mpoly_ctx.get(tuple("egdbmzkt"), 3)
E,G,D,B,M,Z,_,_ = R.gens()
BASE = {"E": E, "G": G, "D": D-M, "Plus": Z, "Minus": Z}


def forms(walks, q):
    """Extract the weighted homogeneous component after taking cube roots.

    The pressure constants in the zero chart vanish.  In the other two
    charts they lie in the prime field, so taking a cube root fixes them.
    """
    ratios = target()
    args = (M+1,B,2*(M-1),D,E,G,2*(M**2-1)+M-D,-q*Z)
    for n in ORDERS[abs(q)]:
        degree = n//(6 if n%6 == 0 else 2)
        p = R.from_dict({tuple(int(j) for j in m):int(c)%3
                         for m,c in walks[n].to_dict().items() if int(c)%3})
        if not n%6:
            root = R.from_dict({tuple(int(j)//3 for j in m): int(c)
                                for m,c in p.to_dict().items()})
            if p != root**3:
                raise ValueError(f"Row {n} is not a cube")
            p = root
        f = p.compose(*args)-q*(ratios[n//2-2]%3 if q else 0)*Z**degree
        yield R.from_dict({tuple(int(j) for j in m):int(c) for m,c in f.to_dict().items()
                           if sum(m)+m[0] == degree})


def sparse(f):
    xs = []
    for (e,g,d,b,m,z,k,t),c in f.to_dict().items():
        assert k == t == 0
        xs.append(sum(int(digit) << (5*i) for i,digit in enumerate((g,d,e,b,m,0,z,0,c))))
    return sorted(xs)


def table(rows):
    src = """import Turns.ReversalRepeatFinLinkBase
import Turns.ReversalPolesChartDecode

/-! # The three lists of secondary homogeneous rows -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def orders (q : ℤ) : List ℕ :=
  if q = 0 then [12,8,24,10,30,14,16,20,22] else [4,12,8,10,14,16,20,22]

"""
    for q,tag in [(0,"zero"),(1,"positive"),(-1,"negative")]:
        src += f"def {tag}Rows : List (List ℕ) := [\n"
        src += ",\n".join("  ["+",".join(map(str,sparse(f)))+"]" for f in rows[q])
        src += "]\n\n"
    return src + """def rows (q : ℤ) : List (List ℕ) :=
  if q = 0 then zeroRows else if q = 1 then positiveRows else negativeRows

end Turns.Reversal.Poles.Secondary
"""


def save(suffix, src, check):
    path = ROOT / "turns/Turns" / ("ReversalRepeatFin"+suffix+".lean")
    if check:
        if path.read_text() != src:
            raise ValueError(f"Generated content differs for {path}.")
    elif not path.exists() or path.read_text() != src:
        path.write_text(src)
    print(path.name,flush=True)


def packed(f):
    """Encode G,D,Z in the outer key and B,M,E as two-bit coefficients.

    The Lean elaborator unpacks each numeral to 32-bit positions. The
    doubled weight assigned to each generator bounds all six exponents.
    """
    data = {}
    for (e,g,d,b,m,z,k,t),c in f.to_dict().items():
        assert k == t == 0
        key = int(g+17*d+289*z)
        index = int(b+33*m+1089*e)
        data[key] = data.get(key,0)+(int(c) << (2*index))
    return "["+",".join(f"({key},inflate 0x{v:x})" for key,v in sorted(data.items()))+"]"


def solve(binary, fs, q, tag, power):
    weights = (2,1,1,1,1,1) if q else (2,1,1,1,1)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        system, base, sol = map(lambda s:path/s,("system","base","cof"))
        with system.open("w") as stream:
            print(len(weights),*weights,file=stream)
            for f in fs:
                write_poly(stream, weights, f)
        with base.open("w") as stream:
            write_poly(stream, weights, BASE[tag])
        subprocess.run([str(binary), str(system), str(base), str(power), str(power),
                        str(sol), "1"],check=True,stdout=subprocess.DEVNULL)
        with sol.open() as stream:
            assert list(map(int,next(stream).split())) == [len(weights),*weights]
            degree = power*(2 if tag=="E" else 1)
            assert list(map(int,next(stream).split())) == [power,degree]
            accum = R.constant(0)
            for j,n in enumerate(ORDERS[abs(q)]):
                idx,wt,size = map(int,next(stream).split())
                w = n//(6 if n%6 == 0 else 2)
                assert j == idx and wt + w == degree
                cs = {}
                for _ in range(size):
                    key,c = map(int,next(stream).split())
                    ms = tuple((key >> (6*i)) & 63 for i in range(8))
                    assert sum(ms)+ms[0] == wt and ms not in cs
                    cs[ms]=c
                a = R.from_dict(cs)
                accum += fs[j]*a
                yield 2*w, a
            if accum != BASE[tag]**power:
                raise ValueError(f"Invalid secondary identity for {tag}")


def proofs(tag, check):
    """Check one direct combination or eight complementary buckets."""
    count = 1 if tag == "Zero" else 8
    src=f'''import Turns.ReversalRepeatFin{tag}
import Turns.ReversalRepeatFinTargets
import Turns.ReversalRepeatFinBuckets

/-! # Checking the secondary products for {tag.lower()} -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

'''
    for s in (['E','D','G'] if tag=='Zero' else [tag]):
        eqs=f"(target{s} :: eqs{s})"
        if count==1:
            src+=f"""theorem product{s} :
    ({eqs}.map fun e => e.left * e.right).sum = 0 :=
  Conv.checked (by decide +kernel)

"""
        else:
            for i in range(count):
                src+=f"""private theorem check{s}{i} :
    Conv.check (Conv.part ({eqs}.map (partition {count})) {i}) = true :=
  by decide +kernel

"""
            src+=f"""theorem product{s} :
    ({eqs}.map fun e => e.left * e.right).sum = 0 := by
  apply partition_ok (n := {count})
  intro i
  fin_cases i
"""
            for i in range(count):
                src+=f"  · exact check{s}{i}\n"
    src+="\nend Turns.Reversal.Poles.Secondary\n"
    save("Check"+tag, src, check)


def certs(binary, rows, check):
    for q,tag in [(0,"Zero"),(1,"Plus"),(-1,"Minus")]:
        fs = rows[q]
        src = """import Turns.ReversalFiniteCheck
import Turns.ReversalFiniteLiteral

/-! # Packed secondary certificate factors -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxRecDepth 200000
set_option maxHeartbeats 0
"""
        for i,f in enumerate(fs):
            src += f"def lhs{tag}{i} : Conv.Input := "+packed(f)+"\n"
        for name,power in TARGETS[q]:
            terms=[]
            count=0
            for i,(w,a) in enumerate(solve(binary,fs,q,name,power)):
                src += f"def rhs{name}{i} : Conv.Input := "+packed(a)+"\n"
                terms.append(f"⟨{w},lhs{tag}{i},rhs{name}{i}⟩")
                count += packed(fs[i]).count("inflate")*packed(a).count("inflate")
            print(name,count,"products",flush=True)
            src += f"def eqs{name} : List Conv.Equation := [\n"+",\n".join(terms)+"]\n"
        src += "\nend Turns.Reversal.Poles.Secondary\n"
        save(tag,src,check)
        proofs(tag, check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    walks = archive.load(30)
    rows = {q: list(forms(walks,q)) for q in TARGETS}
    save("Data", table(rows), args.check)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory)/"reduce"
        subprocess.run(["c++","-std=c++17","-O3","-pthread",
                        str(Path(__file__).with_name("cycle_cofactors.cpp")),"-o",str(binary)],check=True)
        certs(binary, rows, args.check)


if __name__ == "__main__":
    main()
