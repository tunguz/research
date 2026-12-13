"""Exact controls for the complex amplitude constraints and their phase consequences."""
from copy import deepcopy
import json
from pathlib import Path
import sys

from model import I, GROUPS, Q, equations, build, mul, dot, norm, conj
from signs import restrictions, phase_conflict

if not __debug__:
    raise RuntimeError("enable assertions")


def frame(d,phase):
    # First three columns of the reflection mapping the fourth basis vector to d.
    u = [x-int(i==3) for i,x in enumerate(d)]
    return [[mul((int(i==j)-u[i]*u[j]/(1-d[3]),0),phase[j])
             for j in range(3)] for i in range(4)]


def good():
    roots = [[Q(1,2)]*4, [Q(0),Q(1,3),Q(2,3),Q(2,3)],
             [Q(j,7) for j in (2,3,6,0)], [Q(1,2)]*4]
    one,i,r,s = (1,0),(0,1),(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))
    phases = [(one,one,one),(one,i,s),(r,i,one),(s,one,r),
              (s,one,i),(one,r,i),(i,r,s),(one,i,r)]
    A = sum((frame(d,phases[k]) for k,d in enumerate(roots)),[])
    B = sum((frame(d,phases[4+k]) for k,d in enumerate(roots[::-1])),[])
    K = [[dot([mul(z,(h,0)) for z,h in zip(a,(9,10,10))],b) for b in B] for a in A]
    def coeff(seq):
        return [str(x) for d in seq for x in d]
    return dict(scale=281,d=coeff(roots),e=coeff(roots[::-1]),
                alice=[str(1-t*t) for d in roots for t in d],
                bob=[str(1-t*t) for d in roots[::-1] for t in d],
                table=[[[str(x),str(y)] for x,y in row] for row in K],
                rows=[''.join('1' if norm(z) else '0' for z in row) for row in K])


def twist(data,x,y):
    wrong = deepcopy(data)
    for i in GROUPS[x]:
        for j in GROUPS[y]:
            a,b = wrong['table'][i][j]
            wrong['table'][i][j] = [str(-Q(b)),a]
    return wrong


def expect_failure(data,tag):
    try:
        equations(data,game=False)
    except ValueError as e:
        assert tag in str(e), (tag,str(e))
        return
    raise AssertionError('accepted '+tag)


def loops():
    # Four columns of each input are present. Unspecified entries are unconstrained.
    for name in ('square','triangle'):
        data = json.loads(Path(__file__).with_name(name+'.json').read_text())
        rows = data['rows']
        v = list(restrictions(rows))
        assert all(row for row,s in v)  # no empty versus singleton contradictions
        assert len(v)==(2 if name=='square' else 3)
        assert sum(s for row,s in v)%2
        assert phase_conflict(rows)==len(v)
        assert all(not phase_conflict([line[:j]+'?'+line[j+1:] if k==i else line
                                       for k,line in enumerate(rows)])
                   for i in I for j in I if rows[i][j]!='?')
        print("PASS",name,len(v),"term phase contradiction")
        yield data


def class_bound(a,b,unforced):
    best = 0
    for x in range(1,min(3,a)+1):
        for y in range(1,min(3,b)+1):
            if x+y <= (3 if unforced else 5):
                best = max(best,x*y+class_bound(a-x,b-y,unforced))
    return best


def main():
    assert class_bound(4,4,False)==8 and class_bound(4,4,True)==5
    print('PASS at most 8 single-phase blocks, 5 without forced replies')
    data = good()
    equations(data,game=False)
    assert phase_conflict(data['rows']) is None
    for x in range(4):
        for y in range(4):
            expect_failure(twist(data,x,y),'Gram')
    bad = deepcopy(data)
    bad['alice'][1]='4/5'
    expect_failure(bad,'physical weight')
    bad = deepcopy(data)
    bad['d'][0]='-1/2'
    expect_failure(bad,'kernel sign')
    bad = deepcopy(data)
    bad['table']=[[['1','0'] if (i%4+j%4)%2 else ['-1','0'] for j in I] for i in I]
    bad.update(d=['1/2']*16,e=['1/2']*16,alice=['3/4']*16,bob=['3/4']*16,
               rows=['1'*16]*16,scale=16)
    expect_failure(bad,'rank three')
    print('PASS exact complex table, all 16 individual phase changes rejected, weight, gauge and rank controls')
    masks = list(loops())
    if '--solver' in sys.argv:
        for d,game,expected in [(data,False,'sat'),(data,True,'unsat'),
                                (twist(data,2,3),False,'unsat')]+[(x,False,'unsat') for x in masks]:
            s = build(d,game)
            s.set(timeout=10000)
            result = str(s.check())
            assert result==expected, result
            print("solver control",result,flush=True)


if __name__=='__main__':
    main()
