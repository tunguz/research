"""Execute multiplication source with symbols for upward-rounded corners."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import subprocess as sp
import tempfile

from binary import ROOT, HEADERS, check, source

HERE = Path(__file__).resolve().parent
ANNULUS = ROOT/'review/trapping-independent/annulus.hpp'

PREAMBLE = r"""
#include <iostream>
#include <stdexcept>
void need(bool b){if(!b) throw std::logic_error("outside symbolic language");}
// An atom is +/- one endpoint. A result is +/- max of upward products.
// var=1,2 for x, 3,4 for y. Bit 4*i+2*j+k represents the corner
// (-1)^i x_j y_k inside U(...), i,j,k in {0,1}.
struct E {
    int var,sign,pol,bits;
    E operator-() const {return {var,-sign,-pol,bits};}
    bool operator<(int n)const{need(var && !n);return sign<0;}
    bool operator>(int n)const{need(var && !n);return sign>0;}
    bool operator<=(int n)const{need(var && !n);return sign<=0;}
    bool operator>=(int n)const{need(var && !n);return sign>=0;}
};
E operator*(E a,E b){
    if(a.var>2)return (need(b.var<=2),b*a);
    need(a.var>0 && b.var>2);
    int k=4*(a.pol!=b.pol)+2*(a.var-1)+b.var-3;
    return {0,0,1,1<<k};
}
E join(E a,E b){
    need(a.pol==1 && b.pol==1 && a.bits && b.bits);
    return {0,0,1,a.bits|b.bits};
}
void out(const char* label,E lo_neg,E hi){
    need(lo_neg.bits && hi.bits && lo_neg.pol==1 && hi.pol==1);
    std::cout<<" "<<label<<" "<<lo_neg.bits<<" "<<hi.bits;
}
"""


def sliced(text, left, right):
    check(text.count(left)==1, 'source start',left)
    i = text.index(left)
    j = text.index(right,i+len(left))
    # The primitive language uses only sign tests, atom negations, products,
    # interval construction and max. Reject unsupported operations via E.
    return text[i:j].replace('double','E').replace('std::max(','join(').replace('max(','join(')


def build_source():
    blocks = [PREAMBLE]
    main = []
    for name in HEADERS:
        t,data = source(name)
        h = data.decode()
        decl = ['namespace '+name+' {']
        if t==1:
            decl += ['struct I{E l,h; I(E a):l(a),h(a){} I(E a,E b):l(a),h(b){}};',
                     sliced(h,'inline I operator*(I','inline I sq(')]
            low,high = '-r.l','r.h'
        if t==2:
            decl += ['struct I{E lo,hi; I(E a):lo(a),hi(a){} I(E a,E b):lo(a),hi(b){}};',
                     sliced(h,'inline I operator-(I x) {','inline I operator+(I'),
                     sliced(h,'inline I operator*(I x,I','inline I sq('),
                     sliced(ANNULUS.read_text(),'inline I scale(','inline I advance(')]
            low,high = '-r.lo','r.hi'
        if t==3:
            decl += ['struct I{E neg,top;',
                     sliced(h,'I operator-()const','I operator+(I'),
                     sliced(h,'I operator*(double','I sq()const'), '};']
            low,high = 'r.neg','r.top'
        if t==4:
            decl += ['struct I{E n,p;};',sliced(h,'inline I operator-(I x) {','inline I lapse(')]
            low,high = 'r.n','r.p'
        decl += ['void emit(const char* k,I r){out(k,'+low+','+high+');}', '}']
        blocks += decl
        code = ['{ using namespace '+name+';',
                ('I x{a,b},y{c,d};' if t<=2 else 'I x{-a,b},y{-c,d};')]
        def emit(k,op,condition='true'):
            code.append('if('+condition+')emit("'+name+'.'+k+'",'+op+');')
        emit('mul','x*y')
        if t!=3:
            emit('left','c*x')
        if t!=4:
            emit('right','x*c')
        if t==2:
            emit('scale','scale(y,x)','c>=0')
            emit('annulus','product(x,y)')
        if t==3:
            emit('times_pos','x.times_pos(y)','c>=0')
        if t==4:
            emit('pos','pos(y,x)','c>=0')
        main += code+['}']
    blocks += ['int main(){int i,j,k,l; while(std::cin>>i>>j>>k>>l){',
               'E a{1,i,1,0},b{2,j,1,0},c{3,k,1,0},d{4,l,1,0};', *main,
               'std::cout<<"\\n";}}']
    return '\n'.join(blocks)+'\n'


def dominates(mask,neg,x,y,scalar):
    # Compute the preorder of the four exact products for the fixed signs.
    # A path can change either factor using a known monotonicity. No product
    # involving two independent changing factors is compared by magnitude.
    if mask & ~(15<<(4*neg)):
        return False
    chosen = {i for i in range(4) if mask & (1<<(4*neg+i))}
    reach = [{i} for i in range(4)]
    def edge(i,j,s):
        if s>=0:
            reach[i].add(j)
        if s<=0:
            reach[j].add(i)
    sign = -1 if neg else 1
    for j in range(2):
        edge(j,2+j,sign*y[j])
        edge(2*j,2*j+1,0 if scalar else sign*x[j])
    for k in range(4):
        for i in range(4):
            if k in reach[i]:
                reach[i].update(reach[k])
    return all(r&chosen for r in reach)


def audit():
    text = build_source()
    signs = list(combinations_with_replacement((-1,0,1),2))
    jobs = list(product(signs,repeat=2))
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp)/'symbolic.cpp'
        file.write_text(text)
        exe = Path(tmp)/'probe'
        sp.run(['clang++','-std=c++20','-O0',file,'-o',exe],check=True)
        lines = sp.check_output([exe],input=''.join('%d %d %d %d\n'%(x+y) for x,y in jobs),
                                text=True).splitlines()
    seen,failed = Counter(),Counter()
    for (x,y),line in zip(jobs,lines,strict=True):
        words = line.split()
        check(len(words)%3==0, 'bad symbolic output')
        names = set()
        for i in range(0,len(words),3):
            label,lo,hi = words[i:i+3]
            check(label not in names,'duplicate',label)
            names.add(label)
            scalar = label.endswith(('.left','.right'))
            if scalar and y[0]!=y[1]:
                continue # one representative of each of the three scalar signs
            signs_y = (y[0],)*2 if scalar else y
            seen[label] += 1
            if not (dominates(int(lo),1,x,signs_y,scalar) and dominates(int(hi),0,x,signs_y,scalar)):
                failed[label] += 1
    check(len(seen)==17,'incomplete route list',seen)
    for label,n in seen.items():
        check(n==(36 if label.endswith(('.mul','.annulus')) else 18),label,n)
    # Under this order abstraction the pre-fix branch fails all six x
    # classes with negative scalar. Degenerate zero boxes can still be safe.
    check(failed=={'historical.left':6},'unexpected results',failed)
    return dict(status='PASS_SCOPED',source_sha256={k:v[2] for k,v in HEADERS.items()},
                annulus_sha256=sha256(ANNULUS.read_bytes()).hexdigest(),
                extracted_program_sha256=sha256(text.encode()).hexdigest(),
                checked_sign_cells=seen,undischarged=failed)


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path)
    args = ap.parse_args()
    result = json.dumps(audit(),sort_keys=True,indent=2)+'\n'
    if args.out:
        args.out.write_text(result)
    print(result,end='')
