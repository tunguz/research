"""Fixed-profile SAT with quotient degree counts and sparse-support constraints."""
from itertools import combinations
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"local"))
import moments
sys.path.insert(0,str(HERE.parent/"round45"))
from refine import Refined,base
from local import filter as local_filter
import ranks, phases


class Exceptional(Refined):
    def gate(self,tag,lits,both=True):
        """Equivalence, including empty conjunctions/disjunctions."""
        lits=list(lits)
        v=self.new()
        if both:
            for x in lits:
                self.add(tag,[-v,x])
            self.add(tag,[v]+[-x for x in lits])
        else:
            for x in lits:
                self.add(tag,[v,-x])
            self.add(tag,[-v]+lits)
        return v

    def counts_to(self,lits,cap):
        """Return thresholds one through cap, in order."""
        # Totalizer outputs in PySAT are only one-way. For counts that
        # actually classify geometry we need equivalence, so use a recurrence.
        row=[]
        for x in lits:
            row=[self.gate("prefix",([row[j]] if j<len(row) else [])+
                ([x] if not j else [self.gate("prefix",[x,row[j-1]])]),False)
                for j in range(min(len(row)+1,cap))]
        return row

    def atleast(self,lits,k,guard=()):
        from pysat.card import CardEnc
        if len(lits)<k:
            self.add("amount",list(guard))
        elif k>0:
            cnf=CardEnc.atleast(lits=lits,bound=k,top_id=self.n,encoding=1)
            self.n=max(self.n,cnf.nv)
            for c in cnf.clauses:
                self.add("amount",list(guard)+c)

    def __init__(self,a,b,*,kind="free",order=False,useful=True,closure=True,obstruction=True):
        super().__init__(a,b,order=order,useful=useful)
        self.roots=[[r[i] for i,r in enumerate(side)] for side in self.maps]
        self.heavy=[]
        self.keep=[]
        self.carrier=[]
        for f,(groups,_,E) in enumerate(self.sides):
            gram=self.grams[f]
            for i,row in enumerate(gram):
                for g in groups:
                    self.add("gram_span",[row[t] for t in g])
                for k,r in self.maps[f][i].items():
                    if k!=i:
                        for u,v in zip(row,gram[k]):
                            self.add("gram_copy",[-r,-u,v])
                            self.add("gram_copy",[-r,u,-v])
            high=[]
            live=[]
            pool=[]
            for i,row in enumerate(E):
                incident=[self.gate("quotient",[root,-p])
                          for root,p in zip(self.roots[1-f],row)]
                one,two,three=self.counts_to(incident,3)
                root=self.roots[f][i]
                high.append(self.gate("three",[root,three]))
                live.append(self.gate("sparse",[root,-three]))
                mark=self.new()
                self.add("two",[-mark,live[-1]])
                self.add("two",[-mark,two])
                pool.append(mark)
            self.heavy.append(high)
            self.keep.append(live)
            self.carrier.append(pool)
        # A vertex on a residual cycle must retain both its neighbours.
        for f,(_,_,E) in enumerate(self.sides):
            for i,row in enumerate(E):
                mark=self.carrier[f][i]
                for j,x in enumerate(row):
                    self.add("cycle",[-mark,x,-self.roots[1-f][j],self.carrier[1-f][j]])
        self.deficit=[]
        for (groups,_,_),live in zip(self.sides,self.keep):
            for g in groups:
                self.deficit.extend(-z for z in self.counts_to([live[i] for i in g],3))
        self.exception_counts=self.counts_to(self.deficit,3)
        if obstruction:
            for pool in self.carrier:
                for d in range(3):
                    self.atleast(pool,5*(3-d),[self.exception_counts[d]])
        if closure:
            self.shared_axes()
        aliases=[-v for row in self.roots for v in row]
        high=sum(self.heavy,[])
        # With at most six settings on one side, the sparse theorem
        # requires a duplicate or a degree-three incidence. All three
        # exceptional strata below already impose this clause.
        if obstruction and min(len(a),len(b))<=6 and kind in ("free","sparse"):
            self.add("sparse_theorem",aliases+high)
        if kind=="planes":
            for v in aliases:
                self.add("class",[-v])
            self.add("class",high)
        elif kind=="copies":
            for v in high:
                self.add("class",[-v])
            self.add("class",aliases)
        elif kind=="mixed":
            self.add("class",aliases)
            self.add("class",high)
        elif kind=="sparse":
            for v in aliases+high:
                self.add("class",[-v])
        elif kind!="free":
            raise ValueError(kind)

    def shared_axes(self):
        # For ternary projective inputs an opposite singleton response
        # identifies the corresponding axis in this orientation.
        for f,(groups,_,E) in enumerate(self.sides):
            for g in groups:
                if len(g)!=3:
                    continue
                for i in g:
                    h,k=[x for x in g if x!=i]
                    for j in range(len(E[i])):
                        # In these coordinates the Gram on the other side
                        # is the ordinary inner product. Its j row MUST
                        # be the support row of i.
                        for u,v in zip(self.grams[1-f][j],E[i]):
                            self.add("axis",[E[h][j],E[k][j],-u,v])
                            self.add("axis",[E[h][j],E[k][j],u,-v])


def proof(mask):
    c=moments.discover(mask)
    if c is not None:
        return "moment",c,moments.verify(mask,c)
    c=ranks.discover(mask)
    if c:
        # This proof relies also on the rank-forcing zeros and distinctions.
        # Conservatively retain the entire mask.
        return "rank",c,set(range(sum(mask["alice"])*sum(mask["bob"])))
    c=local_filter.discover(mask)
    if c:
        return "reduced",c,local_filter.verify(mask,c)
    return "pending",None,set()
