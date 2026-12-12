"""Recover all possible extra answers after selecting Alice triples."""
from pathlib import Path
import sys
from collections import Counter
from functools import reduce
from operator import or_
from itertools import combinations,product

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'round47'/'heavy'))
from keys import canonical,slots,need


def bits(x):
    return [1<<i for i in slots(x)]


def wt(x):
    return bin(x).count('1')


def parse(line):
    a,b=[list(map(int,z.split())) for z in line.split(':')]
    need(len(a)==15 and len(set(a))==15 and all(wt(v)==2 for v in a),'simple edges')
    need(4<=len(b)<=5 and all(wt(v)==3 for v in b) and wt(sum(b))==3*len(b),'Bob triples')
    return a,b


def trial(a,b):
    used=sum(b)
    deg=Counter(t for v in a for t in bits(v))
    high=sum(k>2 for k in deg.values())
    need(high<=2,'number high')
    new=1<<max(v.bit_length() for v in a)
    conflict=set(a)
    degree={v:sum(deg[t]-1 for t in bits(v)) for v in a}
    rows=[a[i:i+3] for i in range(0,15,3)]
    # Up to two old columns and enough fresh columns to pad to degree two.
    potential=[]
    for k in range(3):
        for part in combinations(sorted(deg),k):
            if sum(deg[t]==2 for t in part)>2-high:continue
            y=sum(part)+(3,1,0)[k]*new
            if y in conflict:continue
            potential.append((y,sum(deg[t] for t in part)))
    for i,g in enumerate(rows):
        remain=[]
        for row in product(*(rows[:i]+rows[i+1:])):
            v=reduce(or_,row)
            if all(p&~v for p in b):
                remain.append((v&~used,[p&~v for p in b if wt(p&~v)<=2]))
        remain.sort(key=lambda c:wt(c[0]))
        for y,cost in potential:
            # A replacement preserving the no-common-column rule must not
            # reduce the global count of pairs sharing a column.
            if any(cost-wt(y&v)<degree[v] and not y&g[(j+1)%3]&g[(j+2)%3]
                   for j,v in enumerate(g)):
                continue
            pending=set()
            for free,miss in remain:
                if any(not p&~y for p in miss):continue
                z=free|(y&~used)
                if wt(z)<3:break
                pending.add(z)
            else:
                if possible(pending):
                    yield i,y,bool(pending)


def possible(W):
    """Can disjoint triples of new Bob columns cover the residual words?"""
    if not W:return True
    v=min(W,key=lambda z:(wt(z),z))
    for t in combinations(bits(v),3):
        p=sum(t)
        left={q&~p for q in W if p&~q}
        if all(wt(q)>=3 for q in left) and possible(left):return True
    return False


def expand(a,b):
    rows=[a[i:i+3] for i in range(0,15,3)]
    used=sum(b)
    for i,y,pending in trial(a,b):
        need(not pending,'need more Bob inputs')
        rows[i].append(y)
    out=[]
    for g in rows:
        z=sorted({v&used for v in g})
        out.append([v for v in z if not any(u!=v and not u&~v for u in z)])
    return out


def covered(a,b):
    for row in product(*a):
        w=reduce(or_,row)
        if all(p&~w for p in b):return False
    return True


def check(line):
    a,b=parse(line)
    g=expand(a,b)
    need(covered(g,b),'simultaneous enlargement')
    word=''.join(str(i)*len(v) for i,v in enumerate(g))
    av=sum(g,[])
    cols={z:sum(1<<i for i,v in enumerate(av) if v&z) for z in bits(sum(b))}
    groups=tuple(tuple(sorted(set(cols[z] for z in bits(t)))) for t in b)
    return canonical(word,groups)

