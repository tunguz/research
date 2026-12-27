"""Independent arithmetic checks on the two Stage 4 range generators."""
import argparse
import array
from fractions import Fraction as Q
from math import comb, factorial, lcm
import hashlib
import json
import os
from pathlib import Path
from random import Random
import subprocess

from nodal import FLOW, NEG, ROOT, require


FLOW_DRIVER = r"""
int main() {
    using namespace range_solver;
    int p,d;
    while (cin>>p>>d && d>0) {
        double a[9][9]; matrix(p,d,a);
        cout.write(reinterpret_cast<char*>(a),sizeof(a));
    }
    int n;
    while (cin>>n && n>0) {
        const auto t=basis(n);
        cout.write(reinterpret_cast<const char*>(t.data()),sizeof(double)*t.size());
    }
    string raw;
    while (cin>>raw) {
        auto x=Reader{raw.c_str()}.coeff();
        cout.write(reinterpret_cast<char*>(&x),sizeof(x));
    }
}
"""
NEG_DRIVER = r"""
#undef main
int main() {
    fp_check();
    int p,d;
    while (cin>>p>>d && d>0) {
        for(auto row:weights(p,d))
            cout.write(reinterpret_cast<char*>(row.data()),sizeof(double)*9);
    }
    int n;
    while (cin>>n && n>0) {
        Grid g(n,16,n==512?17:24,n==512?193:273);
        cout.write(reinterpret_cast<char*>(g.basis.data()),sizeof(double)*g.basis.size());
    }
    string raw;
    auto read=[](string s){
        bool neg=s.front()=='-';
        auto n=Reader::dec(s.c_str()+int(neg),s.c_str()+s.size());
        return neg?-n:n;
    };
    while (cin>>raw) {
        string high; cin>>high;
        auto x=big_value(read(high),read(raw));
        cout.write(reinterpret_cast<char*>(&x),sizeof(x));
    }
    fp_check();
}
"""


def inverse():
    # Solve V C = I for evaluation at h/8, h=0,...,8.
    a = [[Q(h,8)**i for i in range(9)] + [Q(k==h) for k in range(9)] for h in range(9)]
    for i in range(9):
        a[i] = [x/a[i][i] for x in a[i]]
        for h in range(9):
            if h != i:
                a[h] = [x-a[h][i]*y for x,y in zip(a[h],a[i],strict=True)]
    b = [row[9:] for row in a]
    d = lcm(*(x.denominator for row in b for x in row))
    return [[int(x*d) for x in row] for row in b], d


def transformed(p, d, bernstein):
    # Rows of the transform of the monomials u^i. Use integer numerators.
    if bernstein:
        cap = lcm(*(comb(8,k) for k in range(9)))
        return [[d**(8-i) * sum(comb(i,k) * p**(i-k) * comb(a,k) * (cap//comb(8,k))
                                for k in range(min(i,a)+1))
                 for i in range(9)] for a in range(9)], d**8*cap
    return [[comb(i,a) * (2*p+1)**(i-a) * (2*d)**(8-i) if i>=a else 0
             for i in range(9)] for a in range(9)], (2*d)**8


def exact_scalar(x, num, den, steps):
    # u=2^-52, even for a cast that chooses either adjacent binary64.
    a,b = x.as_integer_ratio()
    require(abs(a*den-b*num)*((1<<52)-steps) <= steps*abs(b*num), (x,num,den,steps))


def grid_values(values, n, R, negative):
    m = n+1
    target_bits = 44 if negative else 34
    require(len(values)==R*m, 'basis size')
    for i in range(m):
        x = 2*i-n
        c, v, den = 1, x, 1
        for j in range(R):
            a,b = values[i+j*m].as_integer_ratio()
            err = b*c-a*den
            require((negative or err>=0) and abs(err)<<target_bits <= den*b, (n,i,j))
            c,v,den = v,2*x*v-n*n*c,n*den


def test(folder, negative, local, ubsan):
    source = NEG/'ranges.cpp' if negative else FLOW/'range.cpp'
    flags = [os.environ.get('CXX','c++'), '-std=c++20','-O3','-ffp-contract=off']
    if ubsan:
        flags.extend(['-fsanitize=undefined','-fno-sanitize-recover=all'])
    rng = Random(1910)
    mode = 'negative' if negative else 'local' if local else 'flow'
    build = folder/(mode+'_ranges.cpp')
    exe = build.with_suffix('')
    if negative:
        flags += ['-lz']
        src = '#define main original_main\n#include "ranges.cpp"\n' + NEG_DRIVER
        dims = [(p,d) for d in (1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384)
                for p in range(d)]
        grids = (512,1024,2048,4096)
        R = 273
        # At n=512 the 273-mode grid violates the curvature precondition.
        cap = 10**30
        pairs = [(k*cap+s,-k) for k in [-63,-1,1,63] for s in [-1,0,1]]
        pairs += [(rng.randrange(-cap*64,cap*64),rng.randrange(-cap*64,cap*64))
                  for _ in range(500)]
        payload = [f'{b} {a}' for b,a in pairs]
        exacts = [(a*cap+b,1<<164,4) for b,a in pairs]
    else:
        flags += ['-frounding-math']
        src = source.read_text()
        if local:
            for a,b in [('K=17,J=193','K=24,J=273'),('p-32','p-31'),
                        ('q<=46','q<=76'),('p-104','p-164')]:
                require(src.count(a)==1, a)
                src = src.replace(a,b)
        src += FLOW_DRIVER
        # Production prefixes, suffixes and cuts, plus both boundaries of d=4096.
        dims = [] if local else [
            (p,d) for d in (1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384)
            for p in range(d)] + [(p,4096) for p in (0,1,2047,2048,4094,4095)]
        grids = (1024,) if local else (512,1024)
        R = 273 if local else 193
        digits = 76 if local else 46
        v = [0,1,-1,10**digits-1,1-10**digits]
        for i in range(1,digits+1):
            v += [rng.randrange(1-10**i,10**i) for _ in range(8)]
        payload = list(map(str,v))
        exacts = [(x,1<<(164 if local else 104),2*digits) for x in v]
    build.write_text(src)
    subprocess.run([*flags,'-I'+str(source.parent),str(build),'-o',str(exe)],check=True)
    data = [f'{p} {d}' for p,d in dims]+['0 0']+list(map(str,grids))+['0']+payload
    out = array.array('d')
    out.frombytes(subprocess.check_output([str(exe)],input='\n'.join(data).encode()))
    pos = 0
    inv,den0 = inverse()
    for p,d in dims:
        transform,den1 = transformed(p,d,negative)
        for row in transform:
            for col in zip(*inv, strict=True):
                exact_scalar(out[pos], sum(x*y for x,y in zip(row,col,strict=True)), den0*den1, 3)
                pos += 1
    for n in grids:
        nr = 193 if negative and n==512 else R
        size = nr*(n+1)
        grid_values(out[pos:pos+size],n,nr,negative)
        pos += size
    for x,(num,den,p) in zip(out[pos:],exacts,strict=True):
        exact_scalar(x,num,den,p)
    return dict(phase_entries=len(dims)*81, integers=len(exacts), basis=pos-81*len(dims),
                source_sha256=hashlib.sha256(source.read_bytes()).hexdigest())


def margins():
    u = Q(1,1<<52)
    def gamma(m):
        return m*u/(1-m*u)
    inv,den0 = inverse()
    transform,den1 = transformed(0,1,False)
    scaled = [Q(factorial(8)*sum(x*y for x,y in zip(row,col,strict=True)),den0*den1)
              for row in transform for col in zip(*inv,strict=True)]
    require(all(x.denominator==1 and abs(x)<2**31 for x in scaled),'long coefficients')
    for single in (False,True):
        j,k,n = (272,23,1024) if single else (192,16,512)
        limit = 1200 if single else 1000
        require(Q(k*(k-1),2)+Q(j*j*(j*j-1),6*n*n)<limit,'curvature cap')
        losses = limit * gamma(180 if single else 113) + gamma(700 if single else 600) + Q(1,1<<34)
        require((1-gamma(7000))*Q(1,1<<(31 if single else 32)) > losses + 64*u,
                'flow vertex and curvature error')
    require(1+Q(1,1<<38) >= 1/(1-gamma(7000)), 'curvature sum')
    require(Q(1,1<<37)>Q(1,1<<38)+64*u, 'curvature charge')
    require((1-gamma(6600))*Q(1,1<<37) >
            gamma(17)*1200+gamma(350)+(1+gamma(350))*Q(1,1<<44)+64*u,
            'negative vertex and curvature error')
    require((1-gamma(6600))*(1+Q(1,1<<37)) > 1+64*u, 'shape charge')
    require((1<<34)*(1<<60)*Q(1,1<<1074) < Q(1,1<<921), 'flow subnormal margin')
    require(70*32768**8 < 1<<127 and factorial(8)*4096**8 < 1<<127, 'phase integer')
    require((16*384)**8 < 1<<127 and 70*factorial(8)*384**8 < 1<<127, 'Bernstein integer')
    return int(max(map(abs,scaled)))


if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--scratch', type=Path, default=ROOT/'tmp/interval-independent/calls')
    ap.add_argument('--ubsan', action='store_true')
    args = ap.parse_args()
    folder=args.scratch.resolve()
    folder.mkdir(parents=True,exist_ok=True)
    result = dict(ubsan=args.ubsan, largest_phase_multiplier=margins())
    for negative,local in ((False,False),(False,True),(True,False)):
        result['negative' if negative else 'local' if local else 'flow'] = test(
            folder, negative, local, args.ubsan)
    print(json.dumps(result,sort_keys=True,indent=2))
