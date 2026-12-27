"""Additional corner and sign probes on the newer code. Finite regression tests only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,importlib.util,json,subprocess,sys

R=Path(__file__).resolve().parent.parent


def load(file):
    path=R/file
    spec=importlib.util.spec_from_file_location(path.stem,path)
    mod=importlib.util.module_from_spec(spec)
    sys.path.insert(0,str(path.parent))
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.path.pop(0)
    return mod


def tests(d):
    # Degenerate intervals, exact multiples, representable neighbors, zero crossings.
    points=sorted({0,1,-1,2,-2,d,-d,d+1,1-d,-d-1,d-1,3*d+2,-3*d-2})
    seg=list(combinations_with_replacement(points,2))
    for i,((a,b),(c,h)) in enumerate(product(seg,repeat=2)):
        # Positive divisor with a floor that keeps even 44-bit endpoints in range.
        s=max(1,d//32)+abs(c)
        t=s+abs(h)
        k=(-2,-3,-1,0,1,2,7)[i%7]
        corners=list(product((a,b),(c,h)))
        div=[F(x*d,y) for x,y in product((a,b),(s,t))]
        mul=[F(x*y,d) for x,y in corners]
        scale=[F(x*k) for x in (a,b)]
        yield (a,b,c,h,s,t,k),[mul,div,scale]


def check(name,actual,targets,strict):
    for (a,b),ex in zip(actual,targets,strict=True):
        if not (a<=min(ex)<=max(ex)<=b):
            raise ValueError((name,'inward',a,b,ex))
        if strict and (a!=min(ex).__floor__() or b!=max(ex).__ceil__()):
            raise ValueError((name,'not sharp',a,b,ex))


def native(tmp,name,file,typ,lo,hi,bits):
    # Use the header or the entire translation unit preceding the CLI entry point.
    src=(R/file).read_text().split('int main(')[0]
    code=src+f"""
#include <iostream>
int main(){{
    int64_t a,b,c,d,s,t;
    int k;
    while(std::cin>>a>>b>>c>>d>>s>>t>>k){{
        {typ} x(a,b), y(c,d), z(s,t);
        for(auto v:{{x*y,x/z,k*x}})std::cout<<v.{lo}<<" "<<v.{hi}<<" ";
        std::cout<<"\\n";
    }}
    return 0;
}}
"""
    f=tmp/(name+'.cpp')
    f.write_text(code)
    subprocess.run(['clang++','-std=c++20','-O3','-fsanitize=undefined',
                    '-fno-sanitize-recover=all','-Wno-pragma-once-outside-header',
                    f,'-o',tmp/name],check=True)
    items=list(tests(1<<bits))
    request=''.join(' '.join(map(str,v))+'\n' for v,_ in items)
    got=subprocess.check_output([tmp/name],input=request,text=True)
    for line,(_,ex) in zip(got.splitlines(),items,strict=True):
        a=iter(map(int,line.split()))
        check(name,zip(a,a,strict=True),ex,True)
    return len(items)*3


def python_tests():
    counts={}
    for name,file,cls,scale,lo,hi in [
        ('reset','turn-reconstruction/grid.py','I','Q','l','h'),
        ('edge','turn-reconstruction/boundary/fixed.py','Box','A','l','u'),
        ('cylinder','positive-reconstruction/cylinder/dyadic.py','Box','D','lo','hi'),
        ('rays','trial-reconstruction/rays/build.py',None,'Q',0,1),
        ('contour','gain-reconstruction/circle.py',None,None,0,1)]:
        m=load(file)
        counts[name]=0
        for (a,b,c,h,s,t,k),ex in tests(getattr(m,scale) if scale else 1):
            if name=='contour':
                actual=[m.mul((a,b),(c,h)),m.mul((a,b),(k,k))]
                ex=ex[::2]
            elif name=='rays':
                actual=[m.mul((a,b),(c,h)),m.mul((a,b),m.inv((s,t))),m.times((a,b),k)]
            else:
                box=getattr(m,cls)
                x=box(a,b)
                v=[x*box(c,h),x/box(s,t),x.times(k) if name=='reset' else k*x]
                actual=[(getattr(y,lo),getattr(y,hi)) for y in v]
            check(name,actual,ex,name=='contour')
            counts[name]+=len(ex)
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    a=parser.parse_args()
    counts=python_tests()
    with TemporaryDirectory() as directory:
        for case in [('section','return-reconstruction/interval.hpp','Box','l','h',34),
                     ('window','turn-reconstruction/window/bracket.cpp','B','l','h',44),
                     ('mesh','turn-reconstruction/boundary/mesh.cpp','B','a','b',34)]:
            counts[case[0]]=native(Path(directory),*case)
    report=dict(operations=counts,total=sum(counts.values()),status='PASS_FINITE_SIGN_PROBES')
    print(report)
    a.out.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
