"""Exercise the new finite dot kernel against independent integer arithmetic."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import subprocess
import tempfile

from direct import require

SOURCE = Path(__file__).resolve().parents[1]/'finite/certify.cpp'
S = 2**50
UNIT = 2**20

# Replace the command-line frontend. Turn abort into an exception so each
# negative control can exercise the intended guard without stopping the run.
DRIVER = r"""
#include <iostream>
int main(){
    int n,k,j;
    while(std::cin>>n>>k>>j){
        std::vector<int> h(k),q(n+1);
        std::vector<I> a(n*k),eta(n);
        for(auto &x:h)std::cin>>x;
        for(auto &x:q)std::cin>>x;
        for(auto &x:eta)std::cin>>x;
        for(auto &x:a)std::cin>>x;
        if(!std::cin)return 4;
        try{
            std::vector<Basis> basis(n);
            for(int r=0;r<n;r++)compress(basis[r],a.data()+r*k,h,eta[r]);
            auto t=inspect(j,basis,q.data(),h);
            std::cout<<t.mass<<' '<<digits(t.bound)<<' '<<digits(t.product)
                     <<' '<<digits(t.fee)<<' '<<digits(t.err)<<' '<<digits(t.den)
                     <<' '<<t.terms<<'\n';
        }catch(const std::runtime_error &e){std::cout<<"REJECT "<<e.what()<<'\n';}
    }
}
"""


def source():
    text = SOURCE.read_text()
    head, sep, _ = text.partition('int main(')
    require(sep and head.count('std::abort();')==1,'native adapter needs review')
    return '#include <stdexcept>\n'+head.replace('std::abort();','throw std::runtime_error(txt);')+DRIVER


def exact(h,q,p,j,radii,matrix):
    # Resolve half ties toward +infinity using Euclidean remainders.
    def compress(x):
        a,b = divmod(x,UNIT)
        return a+int(b>=UNIT//2)
    B = [list(map(compress,row)) for row in matrix]
    mass = sum(map(abs,q))
    bound = sum(abs(x)*max(map(abs,y)) for x,y in zip(q,B,strict=True))
    den = S*(2**p)
    target = [int(k==j)*den for k in range(len(h))]
    # Compute each output separately, including exact zeros and with signed
    # integers of unrestricted precision throughout.
    prod,fee,terms = 0,0,0
    for k,H in enumerate(h):
        y = 0
        for t,x in enumerate(q):
            w = B[t][k]*UNIT
            y += x*w
            fee += abs((matrix[t][k]-w)*x)*H
            terms += int(bool(x*w))
        prod += H*abs(target[k]-y)
    err = sum(abs(x)*u for x,u in zip(q,radii,strict=True))
    require(0<mass<2**31 and bound<2**63 and prod+fee+err<den*h[j],'bad positive fixture')
    return ' '.join(map(str,(mass,bound,prod,fee,err,den*h[j],terms)))


def run():
    rng = Random(277310)
    tests,expected = [],[]
    counts = Counter()
    def add(label,h,q,p,j,radii,matrix,reject=None):
        k,n = len(h),len(q)
        require(0<=j<n<=k and len(matrix)==len(radii)==n and all(len(a)==k for a in matrix),'shape')
        tests.append(' '.join(map(str,[n,k,j,*h,p,*q,*radii,*sum(matrix,[])])))
        expected.append(('REJECT '+reject) if reject else exact(h,q,p,j,radii,matrix))
        counts[label]+=1

    for i in range(96):
        n,k = rng.randint(2,11),rng.randint(13,28)
        j,p = i%n,rng.randint(16,30)
        h = [rng.choice([1,6,20,25,60]) for _ in range(k)]
        h[j] = 60
        q = [rng.randint(-11,11) for _ in range(n)]
        q[j] += 2**p
        radii = [rng.randrange(1<<25) for _ in range(n)]
        a = [[rng.randint(-S//1024,S//1024) for _ in range(k)] for _ in range(n)]
        for r,row in enumerate(a):
            row[r] += S
            row[-2] = -UNIT//2
            row[-1] = UNIT//2
        add('signed dense with half ties',h,q,p,j,radii,a)
    for sign in (-1,1):
        add('near signed lift limit',[60,1],[2**29-1],29,0,[1],[[S,sign*(16*S-UNIT)]])
        add('signed 32-bit boundary',[60,1],[2**28],28,0,[1],[[S,sign*2**31*UNIT]])
    for label,p,q,a,eta in [
            ('invalid operator enclosure',16,2**16,S,-1),
            ('invalid operator enclosure',16,2**16,S,S),
            ('operator size',16,2**16,16*S,1),
            ('operator size',16,2**16,-16*S,1),
            ('witness exponent',11,2**11,S,1),
            ('witness exponent',43,1,S,1),
            ('witness mass',16,0,S,1),
            ('witness mass',16,-2**31,S,1),
            ('dot range',30,2**30,8*S,1),
            ('finite defect',16,2**16,0,0),
            ('finite defect',16,2**16,2*S,0)]:
        add('refusal '+label,[20],[q],p,0,[eta],[[a]],label)
    payload = '\n'.join(tests)+'\n'
    code = source()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'fixture.cpp'
        path.write_text(code)
        for flags in (['-O3'],['-O1','-fsanitize=undefined','-fno-sanitize-recover=all']):
            exe = path.with_suffix('')
            subprocess.run(['clang++','-std=c++20',*flags,str(path),'-o',str(exe)],check=True)
            proc = subprocess.run([str(exe)],input=payload,text=True,capture_output=True)
            require(not proc.returncode,proc.stderr)
            for i,(line,want) in enumerate(zip(proc.stdout.splitlines(),expected,strict=True)):
                require(line==want,(i,line,want))
    return dict(status='PASS_PRODUCT_CONTROLS',cases=counts,
                source_sha256=sha256(code.encode()).hexdigest(),builds=['O3','UBSan'])


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
