#!/usr/bin/env python3
"""Check an exact 5 x 11 game for the real signed-basis analogue at Phi_3.

Each tuple (v, w) for Bob encodes the effect w v v^T. Alice measures the
projectors onto normalized basis vectors. All pairs of questions are used.
Accept (a,b) precisely when the respective integer vectors have nonzero
dot product. This predicate has quantum success one by the Born rule on
Phi_3. Testing every deterministic Alice response and all compatible Bob
outcomes certifies that no classical strategy succeeds with certainty.
"""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

AXES = ((1,0,0), (0,1,0), (0,0,1))
ROTATED = ((1,2,2), (2,1,-2), (2,-2,1))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def projectors(basis):
    return [(v,Fraction(1,dot(v,v))) for v in basis]


def measurements():
    alice = [projectors(AXES)]
    for s,t in product((-1,1), repeat=2):
        alice.append(projectors([(x,s*y,t*z) for x,y,z in ROTATED]))
    bob = []
    for i,j in combinations(range(3),2):
        for a,b in ((1,1),(1,2),(2,1)):
            u = [0,0,0]
            v = [0,0,0]
            u[i], u[j] = a,b
            v[i], v[j] = b,-a
            bob.append(projectors([AXES[3-i-j], tuple(u), tuple(v)]))
    for k in (0,1):
        frame=[]
        for r,n in ((1,6),(3,3)):
            for s,t in product((-2,2),repeat=2):
                v=[r,s,t]
                v[0],v[k]=v[k],v[0]
                frame.append((tuple(v),Fraction(n,128)))
        bob.append(frame)
    return alice,bob


def verify():
    alice,bob=measurements()
    game = json.loads(Path(__file__).with_name("real-analogue-game.json").read_text())
    assert game["state"] == [list(axis) for axis in AXES]
    assert game["number_system"] == {"polynomial": [-3, 0, 1], "bracket": [[1, 1], [2, 1]]}
    for key, expected in (("alice", alice), ("bob", bob)):
        decoded = [[(tuple(outcome["vector"]), Fraction(*outcome["weight"])) for outcome in setting]
                   for setting in game[key]]
        assert decoded == expected, f"The encoded {key} measurements differ from the construction"
    for setting in alice+bob:
        for v,w in setting:
            assert any(v) and w > 0
        for i,j in product(range(3),repeat=2):
            assert sum(w*v[i]*v[j] for v,w in setting) == int(i==j)
    words=list(product(range(3),repeat=5))
    survivors=set(words)
    remaining=[]
    for setting in bob:
        excluded=set()
        for word in words:
            if all(any(dot(v,alice[x][a][0])==0 for x,a in enumerate(word)) for v,w in setting):
                excluded.add(word)
        survivors-=excluded
        remaining.append(len(survivors))
        if len(remaining)==9:
            assert survivors=={(a,)*5 for a in range(3)}
    assert remaining[-3:] == [3, 1, 0] and not survivors
    return dict(alice_settings=len(alice),bob_settings=len(bob),bob_outcomes=list(map(len,bob)),
                question_product=55,common_state="Phi_3",alice_words_checked=len(words),
                surviving_words_after_each_bob_setting=remaining)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    print(json.dumps(verify(),indent=2))
