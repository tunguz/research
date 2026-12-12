"""Exact phase obstruction and learned partial masks. See PHASES.md."""
from itertools import combinations
from loss import indices, require


class Table:
    def __init__(self, mask, flip):
        self.flip = flip
        self.R = list(zip(*mask["rows"])) if flip else [tuple(s) for s in mask["rows"]]
        self.C = list(zip(*self.R))
        self.width = sum(mask["bob"])
        self.groups = indices(mask["alice" if flip else "bob"])
        self.col_group = [i for i,g in enumerate(self.groups) for _ in g]

    def cell(self, i, c):
        return c*self.width+i if self.flip else i*self.width+c

    def rules(self):
        for i,h in combinations(range(len(self.R)),2):
            a,b = self.R[i],self.R[h]
            common = [tuple(c for c in g if a[c]==b[c]=="1") for g in self.groups]
            if () in common:
                for pair in common:
                    if len(pair)==2:
                        yield ("cancel",self.flip,i,h,*pair)
            singles = [p[0] for p in common if len(p)==1]
            for c in singles[1:]:
                yield ("match",self.flip,i,h,singles[0],c)
            if a==b and len({self.C[c] for c,v in enumerate(a) if v=="0"})>=2:
                positive = [c for c,v in enumerate(a) if v=="1"]
                for c in positive[1:]:
                    yield ("parallel",self.flip,i,h,positive[0],c)
        # Only triples with a witnessed common zero need consideration.
        triples = {g for col in self.C for g in combinations(
                   [i for i,v in enumerate(col) if v=="0"],3)}
        for g in sorted(triples):
            if len({self.R[i] for i in g}) != 3:
                continue
            for c,col in enumerate(self.C):
                if sum(col[i]=="1" for i in g)==2:
                    yield ("triple",self.flip,*g,c)

    def equation(self, rule, pins=None):
        """Return phase coefficients and RHS in half turns. Optionally track pins."""
        kind,flip,i,h,d,c = rule
        require(flip==self.flip and i<h, "bad orientation")
        def pin(u,v,ch):
            require(self.R[u][v]==ch, "wrong support entry")
            if pins is not None:
                pins.add(self.cell(u,v))
        def distinguish(u,v,col=False):
            L = self.C if col else self.R
            t = next(k for k,(x,y) in enumerate(zip(L[u],L[v])) if x!=y)
            for j in (u,v):
                if col:
                    pin(t,j,L[j][t])
                else:
                    pin(j,t,L[j][t])
        if kind=="triple":
            g=(i,h,d)
            require(h<d, "unsorted triple")
            # In dimension three these row vectors have a linear dependence
            # with every coefficient nonzero, common to all columns.
            if pins is not None:
                z = next(j for j,col in enumerate(self.C) if all(col[u]=="0" for u in g))
                for u in g:
                    pin(u,z,"0")
                for u,v in combinations(g,2):
                    distinguish(u,v)
            u,v = (k for k in g if self.R[k][c]=="1")
            for k in g:
                pin(k,c,"1" if k in (u,v) else "0")
            return {self.cell(u,c):1, self.cell(v,c):-1,
                    (flip,g,u):1, (flip,g,v):-1}, 1

        require(c!=d,"same column")
        for u in (i,h):
            for v in (c,d):
                pin(u,v,"1")

        def missing(group,skip):
            for j in group:
                if j not in skip:
                    pin(i if self.R[i][j]=="0" else h,j,"0")
        if kind=="parallel":
            if pins is not None:
                j,k = next((j,k) for j,k in combinations(
                    [t for t in range(len(self.C)) if self.R[i][t]==self.R[h][t]=="0"],2)
                    if self.C[j]!=self.C[k])
                distinguish(j,k,True)
                for u in (i,h):
                    for v in (j,k):
                        pin(u,v,"0")
        elif kind=="match":
            require(self.col_group[c]!=self.col_group[d],"not different settings")
            for j in (d,c):
                missing(self.groups[self.col_group[j]],(j,))
        else:
            require(kind=="cancel" and self.col_group[c]==self.col_group[d],"wrong cancellation")
            missing(self.groups[self.col_group[c]],(c,d))
            group = next(g for g in self.groups if all(
                    self.R[i][t]=="0" or self.R[h][t]=="0" for t in g))
            missing(group,())
        return {self.cell(i,d):1,self.cell(h,d):-1,self.cell(i,c):-1,self.cell(h,c):1}, int(kind=="cancel")


def add(vec, scaled, multiplier):
    for key,value in scaled.items():
        total = vec.get(key,0)+multiplier*value
        if total:
            vec[key]=total
        else:
            vec.pop(key,None)


def discover(mask):
    """Integer elimination only. Skipping a non-unit pivot is safe but incomplete."""
    equations = {}
    symbols = {}
    for flip in (0,1):
        table = Table(mask,flip)
        for rule in table.rules():
            expr,rhs = table.equation(rule)
            vec = {symbols.setdefault(k,len(symbols)):v for k,v in expr.items()}
            trace = {rule:1}
            while vec:
                k = max(vec)
                if k not in equations:
                    if abs(vec[k])==1:
                        equations[k] = (vec,rhs,trace)
                    break
                e,b,t = equations[k]
                factor = -vec[k]*e[k]
                add(vec,e,factor)
                add(trace,t,factor)
                rhs = (rhs+factor*b)%2
            if not vec and rhs:
                return [[coef,list(rule)] for rule,coef in trace.items()]
    return None


def verify(mask, certificate):
    """Rebuild only the claimed equations, check exact integer cancellation."""
    tables = [Table(mask,flip) for flip in (0,1)]
    lhs = {}
    rhs = 0
    pins = set()
    for scale, rule in certificate:
        require(type(scale) is int and all(type(i) is int and i>=0 for i in rule[1:]),
                "nonintegral phase proof")
        require(rule[1] in (0,1), "unknown party")
        e,r = tables[rule[1]].equation(rule,pins)
        add(lhs,e,scale)
        rhs += scale*r
    require(not lhs and rhs%2==1, "no phase contradiction")
    return pins

