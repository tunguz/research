"""Separate fixed reduced outcome profiles from Ray-incidence generation."""
from itertools import combinations, combinations_with_replacement, islice, product
from math import prod
from pathlib import Path
import sys
from time import monotonic

PREV = Path(__file__).resolve().parents[1] / "round44"
sys.path.insert(0, str(PREV))
from incidence import Incidence, base
import phases

SHAPES = ((4,11),(5,8),(6,7))


def profiles(shape, choices=(3,4,5)):
    """Canonical representatives under input permutations on each side."""
    return product(*(combinations_with_replacement(choices,n) for n in shape))


def blank(a,b):
    return dict(alice=list(a), bob=list(b), rows=["?"*sum(b)]*sum(a))


class Profile(Incidence):
    """One exact list of active outcomes, with independent effects per input.

    The parent constructor normally couples independent effects to padded
    profiles. Start its slot variables fixed, then impose the reduced rules.
    """
    def __init__(self, a,b, *, order=True, useful=False, plane=True):
        super().__init__(blank(a,b),variable=False,gram=True)
        self.variable = True  # apply reduced checks during separation
        for groups, active, E in self.sides:
            if order:
                self.order(groups,active,E)
            for col in base.transpose(E):
                if useful:
                    self.add("useful",[-x for x in col])
                if plane:
                    for g in groups:
                        for t in combinations(g,5):
                            self.add("plane",[col[i] for i in t])

    def build_maps(self, groups, active, E):
        saved = self.variable
        self.variable = True
        try:
            return super().build_maps(groups,active,E)
        finally:
            self.variable = saved

    def word(self,w,flip):
        # All slots are active, so no activity guard is needed.
        E, groups = (base.transpose(self.E),self.A) if flip else (self.E,self.B)
        killers = [self.new() for g in groups]
        self.add("bob_word" if flip else "alice_word",killers)
        for k,group in zip(killers,groups):
            for j in group:
                self.add("kill",[-k]+[-E[i][j] for i in w])

    def cut(self,pins,tag):
        self.add(tag,[-self.E[i][j] if self.R[i][j] else self.E[i][j]
                      for i,j in (divmod(k,len(self.y)) for k in sorted(pins))])

    def separate_words(self,batch):
        flip = prod(map(len,self.a))>prod(map(len,self.b))
        gen=(base.responses(base.transpose(self.R),self.b,self.a) if flip else
             base.responses(self.R,self.a,self.b))
        count=0
        for w,_ in islice(gen,batch):
            self.word(w,flip)
            count+=1
        return count


def search(a,b, *, seconds=1, steps=100, batch=64, target=1, order=True, useful=False):
    start=monotonic()
    m=Profile(a,b,order=order,useful=useful)
    remaining=lambda: seconds-(monotonic()-start)
    turns=0
    records=[]
    def finish(status):
        return dict(profile=[list(a),list(b)],status=status,turns=turns,
                    words=m.counts["alice_word"]+m.counts["bob_word"],
                    seconds=round(seconds-remaining(),4),records=records)
    try:
        while turns<steps:
            left=remaining()
            if left<=0:
                return finish("time")
            solved=m.solve(left)
            if solved is None:
                return finish("time")
            if not solved:
                return finish("solver-unsat")
            turns+=1
            support=m.decode()
            if m.separate_words(batch):
                continue
            rec=dict(turn=turns,mask=support,representatives=m.representatives())
            records.append(rec)
            proof=phases.discover(support)
            if proof:
                pins=phases.verify(support,proof)
                m.cut(pins,"phase")
                rec.update(decision="phase",certificate=proof,pins=len(pins))
            else:
                rec.update(decision="pending")
                return finish("pending")
            if len(records)>=target:
                return finish("target")
        return finish("steps")
    finally:
        m.cnf.delete()
