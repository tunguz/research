"""Recover whole measurements and relax the resulting predicates."""
import sys
from pathlib import Path
from functools import reduce, lru_cache
from operator import or_, and_
from itertools import product
from collections import Counter

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'round47'/'heavy'))
from keys import canonical, need, slots


def parse(line):
    base,*extra=line.split(';')
    head,tail=base.split(':')
    phase,*B=map(int,tail.split())
    parts,w,*y=head.split()
    if parts=="direct":
        x,*a=map(int,y)
        g=[a[i:i+3] for i in range(0,15,3)]
    else:
        p,*shape=parts.split(',')
        g=[[] for _ in range(5)]
        h=0
        for l in map(int,shape):
            for i in range(abs(l)):
                g[int(w[0])].append((1<<(h+i))|(1<<(h+(i+1 if l<0 else (i+1)%l))))
                w=w[1:]
            h+=abs(l)+(l<0)
        x=1<<(h+len(y))
        for a in g:
            while len(a)<3:a.append(x|int(y.pop(0)))
    return g,x,B,phase,[[abs(int(s)) for s in t.split() if s!="s"] for t in extra]


def compress(g,used):
    out=[]
    for row in g:
        v=sorted({r&used for r in row})
        out.append([u for u in v if not any(t!=u and t&~u==0 for t in v)])
    return out


@lru_cache(None)
def tables(sizes):
    w=[sum(1<<i for i in c) for c in product(*(range(sum(sizes[:i]),sum(sizes[:i+1])) for i in range(len(sizes))))]
    @lru_cache(None)
    def hits(t):
        return sum(1<<i for i,v in enumerate(w) if v&t)
    return (1<<len(w))-1,hits


def relax(a,B):
    av=sum(a,[])
    h={1<<j:sum(1<<i for i,v in enumerate(av) if v>>j&1) for j in slots(reduce(or_,B))}
    g=[[h[1<<j] for j in slots(b)] for b in B]
    sizes=tuple(map(len,a))
    allw,hits=tables(sizes)
    vals=[reduce(and_,map(hits,t)) for t in g]
    if reduce(or_,vals)!=allw:return None
    for i in reversed(range(len(g))):
        missing=allw^reduce(or_,vals[:i]+vals[i+1:],0)
        if not missing:
            del g[i];del vals[i];continue
        for j,c in enumerate(g[i]):
            for k in slots(c):
                z=g[i][j]^(1<<k)
                if not missing & ~hits(z):
                    g[i][j]=z
        vals[i]=reduce(and_,map(hits,g[i]))
    w="".join(str(i)*s for i,s in enumerate(sizes))
    g=tuple(sorted(tuple(sorted(set(t))) for t in g))
    if max(sizes)<=3:return w,g
    # Coalesce identical rows within each input after deleting incidences.
    masks=[tuple(bool(t>>i&1) for group in g for t in group) for i in range(len(w))]
    keep=[i for i,v in enumerate(w) if not any(w[j]==v and masks[i]==masks[j] for j in range(i))]
    return "".join(w[i] for i in keep),tuple(tuple(sum(((t>>i)&1)<<k for k,i in enumerate(keep)) for t in group) for group in g)


def direct(line):
    a,x,b,p,extras=parse(line)
    B=[t if i<p else t|x for i,t in enumerate(b)]
    used=reduce(or_,B)
    for g,e,txt in zip(a,extras,line.split(";")[1:]):
        g.extend(e)
        if "s" in txt:g.append(x)
    return relax(compress(a,used),B)


def ordinary(lines):
    seen=set()
    hard=[]
    for line in lines:
        case=direct(line)
        if case is None:hard.append(line)
        else:seen.add(case)
    return {canonical(*s) for s in seen},hard


def complete(line,stats):
    """Restore extra Bob inputs only if the enlarged Alice lists require them."""
    a,x,b,p,extras=parse(line)
    start=tuple(frozenset((t&(2*x-1),bin(t//(2*x)).count("1")) for t in row) for row in extras)
    choices=[i for i in range(p,len(b)) if not b[i]&x]
    seen=set()
    def walk(B,rows,top):
        state=(B,rows)
        if state in seen:return
        seen.add(state)
        stats['nodes']+=1
        used=reduce(or_,B)|x
        groups=compress([g+[t for t,_ in e] for g,e in zip(a,rows)],used)
        game=relax(groups,B)
        if game:
            stats['games']+=1
            yield game
            return
        # Every residual word here uses an optional extra answer.
        must=[{v&used for v in g} for g in a]
        price=6
        for w in product(*groups):
            z=reduce(or_,w)
            if any(not t&~z for t in B):continue
            pay=[i for i,t in enumerate(w) if t not in must[i]]
            if len(pay)<price:
                price=len(pay)
                best=w,pay
                if price<=1:break
        need(0<price<6,"original cover")
        w,pay=best
        for i in pay:
            new=list(rows)
            new[i]=frozenset((v,h) for v,h in rows[i] if v&used!=w[i])
            yield from walk(B,tuple(new),top)
        if len(B)>=8:return
        # A new group can use x again, other old columns at most once.
        # The rest are anonymous columns with no originally selected neighbour.
        possible=reduce(or_,w)&x
        fresh=0
        for i,t in enumerate(w):
            options=[(v,h) for v,h in rows[i] if v&used==t]
            fresh+=max([0]+[h for v,h in options])
            for v,h in options:possible|=v&~used
            for v in a[i]:
                if v&used==t:possible|=v&~used
        t=possible
        while True:
            for n in range(max(0,3-bin(t).count('1')),fresh+1):
                anon=((1<<n)-1)*top
                nxt=t|anon
                new=[]
                for e in rows:
                    allowed=set(e)
                    if n:
                        for v,h in e:
                            if h:
                                for j in range(n):
                                    allowed.add((v|(top<<j),h-1))
                                    if h==2:
                                        for l in range(j):
                                            allowed.add((v|(top<<j)|(top<<l),0))
                    new.append(frozenset(allowed))
                yield from walk(tuple(sorted(B+(nxt,))),tuple(new),top<<n)
            if not t:break
            t=(t-1)&possible
    for s in range(1<<len(choices)):
        B=b[:]
        for j,i in enumerate(choices):
            if s>>j&1:B[i]|=x
        yield from walk(tuple(sorted(B)),start,2*x)


def special(lines):
    stats=Counter()
    raw={game for line in lines for game in complete(line,stats)}
    return {canonical(*k) for k in raw},stats

