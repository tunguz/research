"""Additional checks for arithmetic.md."""
if not __debug__:
    raise RuntimeError("run without -O")
import itertools as it, math, struct, subprocess as sp, json, tempfile
from pathlib import Path
from fractions import Fraction as Q
p=[0.,math.ulp(0.),2.**-1022,.1,math.nextafter(1.,2.),8.]
pts=[-t for t in p[::-1]]+p
intervals=list(it.combinations_with_replacement(pts,2))
inputs=[(*x,*y,.125,1.25) for x,y in it.product(intervals,repeat=2)]
raw=b''.join(struct.pack('=6d',*r) for r in inputs)
values=[t for group in json.loads(Path('trapping/leaves.json').read_bytes()) for row in group for t in row[5:19]]
probe = '''
#include "trapping/interval.hpp"
#include "flow/sweep.cpp"
static_assert(sizeof(I)==16 && sizeof(Vec)==16);
static_assert(offsetof(I,l)==0 && offsetof(I,h)==8 && offsetof(Vec,z)==0 && offsetof(Vec,w)==8);
int main() {
  prepare();
  finish();
  double v;
  while(cin.read((char*)&v,8))cout<<setprecision(17)<<v<<" ";
}
'''
with tempfile.TemporaryDirectory() as tmp:
    flags=['clang++','-O3','-std=c++20','-frounding-math','-ffp-contract=off','-o',tmp+'/run']
    sp.run(flags+['trapping/controls.cpp'],check=True)
    result=sp.run([tmp+'/run','operations'],input=raw,capture_output=True,check=True)
    sp.run(flags+['-I.','-x','c++','-'],input=probe.encode(),check=True)
    printed=sp.run([tmp+'/run'],input=struct.pack('='+str(len(values))+'d',*values),capture_output=True,check=True)
    if list(map(float,printed.stdout.split()))!=values:raise ValueError('round trip')
def check_dir(dl,du,x,y):
    if not (dl<=x<=y<=du and math.nextafter(dl,math.inf)>x and math.nextafter(du,-math.inf)<y):raise ValueError((dl,du,x,y))
for row,ans in zip(inputs,struct.iter_unpack('=18d',result.stdout),strict=True):
    l,h,m,n,a,b=map(Q,row)
    prod=[x*y for x in (l,h) for y in (m,n)]
    q=[x/y for x in (l,h) for y in (a,b)]
    pairs=[(min(prod),max(prod)),(-2*h,-2*l),(l-n,h-m),(l+m,h+n),
           (0 if m<=0<=n else min(m*m,n*n),max(m*m,n*n))]
    for i,(lower,upper) in enumerate(pairs):check_dir(*ans[2*i:2*i+2],lower,upper)
    check_dir(*ans[12:14],1/b,1/a)
    if not ans[10]<=min(q)<=max(q)<=ans[11]:raise ValueError('division')
print('paired intervals',len(inputs),'binary64 round trips',len(values))
for name in ['base','cut_positive','cut_negative','small','predecessor']:
    r=json.loads(Path('flow',name+'.json').read_bytes())['domain']
    if not (0<Q(r[2])<87 and 0<Q(r[4])<64): raise ValueError('main domain')
    print(name,float(r[2]),float(r[4]))
for sign in 'pm':
    peak=[v['peak'] for v in json.loads(Path('flow/paths.json').read_bytes()) if v['tag']==sign]
    if not all(0<a[10]<87 and 0<a[12]<64 for a in peak): raise ValueError('late domain')
    print(sign,*[max(a[j] for a in peak) for j in (10,12)])
from hashlib import sha256
import sys
path=Path(sys.argv[1])/'coeff.json' if len(sys.argv)>1 else None
if path is not None:
    raw=path.read_bytes()
    receipt=json.loads(Path('flow/receipt.json').read_bytes())
    if sha256(raw).hexdigest()!=receipt['sha256']['coeff.json']:raise ValueError('shape identity')
    rows=json.loads(raw)
    if len(rows)!=129:raise ValueError('shape length')
    for row in rows:
        for w,cap in zip(row['mass'],[2,13,17,2,20,9,25,2],strict=True):
            if not 0<=w[0]<cap*10**70:raise ValueError('mass')
        if max(v[0] for v in row['errors'])>=10**38:raise ValueError('defect')
    print('verified central coefficient bounds')
else:
    print('central coefficient check needs the freshly built coeff.json')
if Q(json.loads(Path('flow/small.json').read_bytes())['domain'][1])<=Q('.218'):
    raise ValueError('raw density floor')
