"""Exercise the actual annulus fast products and the physical -2 boundary call."""
import argparse
from fractions import Fraction as Q
import hashlib
from itertools import combinations_with_replacement, product
import json
import math
import os
from pathlib import Path
from random import Random
import struct
import subprocess

from nodal import ROOT, require

MAIN = r"""
#include <annulus.hpp>
#include <cstdio>
int main(){
    using namespace diamonds;
    start_rounding();
    I x,y;
    while(std::fread(&x,sizeof(I),1,stdin)==1){
        if(std::fread(&y,sizeof(I),1,stdin)!=1) return 2;
        I p(std::min(std::abs(x.lo),std::abs(x.hi)),mag(x));
        auto edge=boundary(I(0,rat(57,1000).hi),y);
        I out[]={product(x,y),scale(p,y),span(x,p,y),advance(x,p,y),edge.b};
        for(I v:out)if(!valid(v))return 3;
        if(std::fwrite(out,sizeof(I),5,stdout)!=5)return 4;
    }
    check_rounding();
}
"""


def oracle(x,y):
    p = sorted(map(abs,x))
    def mul(a,b):
        vals=[u*v for u,v in product(a,b)]
        return min(vals),max(vals)
    def add(a,b):
        return (a[0]+b[0],a[1]+b[1])
    s=mul(p,y)
    y2=(max(y[0],-y[1],0)**2,max(abs(y[0]),abs(y[1]))**2)
    boundary=mul((Q(-1,5),Q(-43,500)),y2)
    return [mul(x,y), s, add(x,mul((0,p[1]),y)), add(x,s), boundary]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--scratch',type=Path,default=ROOT/'tmp/interval-independent/calls')
    ap.add_argument('--ubsan',action='store_true')
    args=ap.parse_args()
    folder=args.scratch.resolve()
    folder.mkdir(parents=True,exist_ok=True)
    src=folder/'annulus_driver.cpp'
    src.write_text(MAIN)
    exe=src.with_suffix('')
    trap=ROOT/'review/trapping-independent'
    flags=[os.environ.get('CXX','c++'),'-std=c++20','-ffp-model=strict',
           '-ffp-contract=off','-O3','-I'+str(trap)]
    if args.ubsan:
        flags+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    subprocess.run([*flags,str(src),'-o',str(exe)],check=True)
    v=[0.,-0.,2.**-1074,2.**-1022,0.1,math.nextafter(1.,0.),1.,math.nextafter(1.,2.),2.]
    grid=list(combinations_with_replacement(sorted(v+[-x for x in v[2:]]),2))
    cases=list(product(grid,repeat=2))
    rng=Random(1221)
    def rand():
        return sorted(math.ldexp(rng.uniform(-1,1),rng.randrange(-1050,480))
                      for _ in range(2))
    cases+=[(rand(),rand()) for _ in range(512)]
    data=b''.join(struct.pack('<4d',*x,*y) for x,y in cases)
    result=subprocess.check_output([str(exe)],input=data)
    for index,((x,y),values) in enumerate(zip(cases,struct.iter_unpack('<10d',result),strict=True)):
        for k,(a,b) in enumerate(oracle(list(map(Q,x)),list(map(Q,y)))):
            require(Q(values[2*k])<=a<=b<=Q(values[2*k+1]),(index,k,x,y))
    print(json.dumps(dict(ubsan=args.ubsan,cases=len(cases),inclusions=5*len(cases),
                          source_sha256={name:hashlib.sha256((trap/name).read_bytes()).hexdigest()
                                         for name in ('annulus.hpp','center.hpp','range.hpp')}),
                     sort_keys=True,indent=2))


if __name__=='__main__':
    main()
