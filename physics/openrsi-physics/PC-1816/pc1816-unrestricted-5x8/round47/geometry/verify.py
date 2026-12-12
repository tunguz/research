"""Round 47 sparse blocks. Pure Python fractions plus one C++17 search."""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
import os, subprocess, tempfile

HERE = Path(__file__).resolve().parent


def require(v, msg):
    if not v:
        raise ValueError(msg)


def worst(ordinary, binary=0, slots=3):
    """Each controller can kill one specified slot with probability 1/q."""
    best = F(0)
    for split in product(range(slots), repeat=ordinary+binary):
        misses = [F(1)]*slots
        for i, s in enumerate(split):
            misses[s] *= F(2,3) if i < ordinary else F(1,2)
        p = F(1)
        for a in misses:
            p *= 1-a
        best = max(best,p)
    return best


def constants():
    expected = [(F(0), F(0)), (F(0), F(0)),
                (F(14,27), F(2,9)), (F(55,81), F(16,27)),
                (F(200,243), F(59,81)), (F(875,729), F(227,243))]
    for m in range(1,7):
        n = 44//m
        single = n*worst(m)
        base, elevated = worst(m-1), worst(m-1,1)
        short = F(1,9) + (n-3)*base + 2*elevated if m>=3 else F(0)
        require((single,short)==expected[m-1],"wrong failure bounds")
        require(short<1 and (m==6 or single<1),"failed union bound")
        print(f"{m}x{n} union bounds {single}, with one shared-axis pair {short}")
    require(worst(4,0,2)+6*worst(5)<1, "already blocked label")
    conditional = worst(5,0,2)+6*worst(5)
    require(conditional == F(245,243), "wrong preliminary bound")
    for slots, shape in [(2,[2,3]),(3,[1,2,2])]:
        for counts in product(range(6),repeat=slots):
            if sum(counts)!=5 or sorted(counts)==shape: continue
            p=F(1)
            for x in counts: p*=1-F(2,3)**x
            require(conditional - worst(5,0,slots) + p < 1,"rare-label split")
    # Representatives of short 2+3 and ordinary 1+2+2.
    for s in set(permutations([0,1,1,2,2])):
        require(any(p[0]<2<=p[1] and [s[j] for j in p[2:]]==[0,1,2]
                    for p in permutations(range(5))), "no distinct representatives")
    require(conditional-6*F(1,243) == F(239,243) < 1,"rare-label overlap")
    print("6x7 conditional bound at the extremal splits",conditional-6*F(1,243))


def unitary_blocks():
    # U U* and U* U have zero off-diagonals. A pair of rows or
    # columns cannot have exactly one common nonzero entry.
    cases={}
    for masks in product(range(1,8), repeat=3):
        cols = tuple(sum(((m>>j)&1)<<i for i,m in enumerate(masks)) for j in range(3))
        if not all(cols): continue
        if any(x&y in (1,2,4) for lines in (masks,cols)
               for i,x in enumerate(lines) for y in lines[:i]): continue
        n = 9-sum(bin(t).count("1") for t in masks)
        cases[n]=cases.get(n,0)+1
        if n in (4,6):
            pairs = [(i,j) for i in range(3) for j in range(3)
                     if masks[i] == 1<<j and cols[j] == 1<<i]
            require(len(pairs) == (1 if n==4 else 3), "missing common axis")
    require(cases=={0:1,1:9,4:9,6:6},"unexpected block types")
    print("3x3 unitary support patterns",sorted(cases.items()))


def replay():
    constants()
    unitary_blocks()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"single")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                       str(HERE/"single.cpp"),"-o",exe],check=True)
        result = subprocess.check_output([exe],text=True).strip()
        require(result == "6x7 singleton blocks, tuples 6077465, no light selection "
                          "58208, needing split propagation 9, unresolved 0","unexpected totals")
        print("PASS", result)


if __name__ == "__main__":
    replay()
