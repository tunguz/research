"""Replay the unit-axis profiles up to permutations of inputs and players."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

MODE1 = set("""00/00 01/02 011/0 02/02 012/0 023/00 000/011 001/023
0111/0 0001/03 0011/02 0012/02 0001/033 0123/01 0001/031 0011/020
0012/223 0013/022 0133/010 0001/0311 0001/0333 0133/012 0011/0202""".split())
MODE2 = set("""001/022 001/020 013/013 0122/01 0123/012 0012/0231
0012/0230 0012/0232 001/02 012/013""".split())
OPEN = set("01/01 012/01 012/012 0012/023 0123/0123".split())


def perms(k):
    return [p+q for p in permutations(range(k)) for q in permutations(range(k,4))]


def profiles():
    for A in range(1,5):
        for B in range(1,A+1):
            if A+B < 4:
                continue
            seen = set()
            for u in product(range(4),repeat=A):
                if A == 4 and len(set(u)) == 1:
                    continue
                for v in product(range(4),repeat=B):
                    if B == 4 and len(set(v)) == 1:
                        continue
                    if (u,v) in seen:
                        continue
                    yield ''.join(map(str,u))+'/'+''.join(map(str,v))
                    for a,b in product(perms(B),perms(A)):
                        x = tuple(a[u[b.index(i)]] for i in range(A))
                        y = tuple(b[v[a.index(j)]] for j in range(B))
                        seen.add((x,y))
                        if A == B:
                            seen.add((y,x))


def mode(key):
    if key == '333/333':
        return 3
    if key in MODE2:
        return 2
    return int(key in MODE1)


def check(key):
    m = mode(key)
    u,v = key.split('/')
    r = subprocess.run([sys.argv[1],u,v,str(m),'450000'],check=True,
                       text=True,capture_output=True)
    a,slash,b,status,count = r.stdout.split()
    assert (a,slash,b,status)==(u,'/',v,'0')
    return int(count)


if __name__ == '__main__':
    keys = list(profiles())
    assert len(keys)==len(set(keys))==514
    assert all(k in keys for k in OPEN|MODE1|MODE2)
    tasks = sorted(set(keys)-OPEN, key=lambda k:(-mode(k),k))
    assert Counter(map(mode,tasks)) == {0:475,1:23,2:10,3:1}
    with ThreadPoolExecutor(max_workers=4) as pool:
        counts = list(pool.map(check,tasks))
    assert len(counts)==509
    print('PASS 509 unit-axis profiles. Total conflicts',sum(counts))
    print('Unresolved',sorted(OPEN))
