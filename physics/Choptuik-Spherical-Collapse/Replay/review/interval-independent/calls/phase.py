"""Check packed signed interpolation, highest-mode operators and face extraction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from random import Random
import subprocess

from nodal import FLOW, ROOT, Power, cheb, require
from ranges import inverse, transformed

MAIN = r"""
#include <phase.cpp>
#include <iostream>
int main() {
    static_assert(sizeof(long)>=8);
    long m[81];
    for (auto& x : m) if (!(cin>>x)) return 1;
    string vals[9];
    while (cin>>vals[0]) {
        const char* ptr[9];
        for (int i=0;i<9;++i) {
            if (i && !(cin>>vals[i])) return 2;
            ptr[i]=vals[i].c_str();
        }
        char buf[400000];
        if (phase(ptr,m,buf,sizeof(buf))) return 3;
        cout<<buf<<"\n";
    }
}
"""


def reference(data, matrix):
    result, axis, linear, face = [],[],[],[]
    for f in range(7):
        fields = [t[f] for t in data]
        for k,weights in enumerate(matrix):
            values = {}
            for field,w in zip(fields,weights,strict=True):
                for t,row in enumerate(field):
                    for i,v in enumerate(row):
                        values[t,i]=values.get((t,i),0)+w*v
            result.append(sum(map(abs,values.values())))
            if f==0 or (k==8 and f<2):
                poly = Power((((t,j),a*b) for (t,i),a in values.items() if a
                              for j,b in enumerate(cheb(i)) if b),0)
                if f==0:
                    axis.append(poly.axis().mass())
                if k==8:
                    delta = Power([((0,0),-1),((0,1),1)],1)
                    linear.append((poly.diff(1)*delta+poly*f).mass())
        if f<2:
            for field in fields:
                for sign in (-1,1):
                    row = [0]*193
                    for t,c in enumerate(field):
                        for i,v in enumerate(c):
                            row[i]+=v*sign**t
                    face.extend(row)
    return result+axis+linear+face


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gmp', default=os.environ.get('GMP_PREFIX'), type=Path)
    ap.add_argument('--scratch',type=Path,default=ROOT/'tmp/interval-independent/calls')
    ap.add_argument('--ubsan', action='store_true')
    args=ap.parse_args()
    folder=args.scratch.resolve()
    folder.mkdir(parents=True,exist_ok=True)
    flags = [os.environ.get('CXX','c++'),'-std=c++20','-O3','-DPRECISION=140','-I'+str(FLOW)]
    if args.gmp:
        g = args.gmp.resolve()
        flags += ['-isystem', str(g/'include'), '-L'+str(g/'lib'), '-Wl,-rpath,'+str(g/'lib')]
    if args.ubsan:
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    exe=folder/'phase'
    source=exe.with_suffix('.cpp')
    source.write_text(MAIN)
    subprocess.run([*flags,str(source),'-lgmp','-o',str(exe)],check=True)
    inv,d0 = inverse()
    tx,d1 = transformed(0,1,False)
    matrix = []
    for row in tx:
        numer = [40320*sum(x*y for x,y in zip(row,col,strict=True))
                 for col in zip(*inv,strict=True)]
        require(all(v%(d0*d1)==0 for v in numer),'integer phase')
        matrix.append([v//(d0*d1) for v in numer])
    rng=Random(14927)
    requests=[' '.join(str(v) for row in matrix for v in row)]
    cases=[]
    for k in range(14):
        if k==0:
            data=[[[[(-1)**(j+t+f)*(j+1)**8] for t in range(17)]
                   for f in range(7)] for j in range(9)]
            data[3][0][-1]+=[0]*191+[-1<<104]
            data[4][1][-1]+=[0]*191+[1<<104]
        else:
            data=[[[[rng.randrange(-1<<105,1<<105) for _ in range(rng.randrange(1,9))]
                    for _ in range(rng.randrange(1,5))] for f in range(7)] for _ in range(9)]
        cases.append(reference(data,matrix))
        requests.extend(json.dumps(node,separators=(',',':')) for node in data)
    lines=subprocess.check_output([str(exe)],input='\n'.join(requests).encode()).splitlines()
    for i,(line,ref) in enumerate(zip(lines,cases,strict=True)):
        actual=list(map(int,line.split()))
        require(actual==ref,('phase',i))
    print(json.dumps(dict(ubsan=args.ubsan, records=len(cases),entries=sum(map(len,cases)),
                     source_sha256=hashlib.sha256((FLOW/'phase.cpp').read_bytes()).hexdigest()),
                     sort_keys=True,indent=2))


if __name__=='__main__':
    main()
