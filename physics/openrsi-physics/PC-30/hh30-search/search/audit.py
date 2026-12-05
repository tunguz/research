"""Non-rigorous side diagnostics to localize a covering failure."""
from diagonal import *
import json
from fractions import Fraction
def read_cert(path):
    d=json.loads((Path(path)/'certificate.json').read_text())
    names=[n['name'] for n in d['hsets']]
    def f(x):
        q=Fraction(x);return mp.mpf(q.numerator)/q.denominator
    nodes=[dict(c=np.array(list(map(f,n['center']))),u=np.array(list(map(f,n['u']))),s=np.array(list(map(f,n['s'])))) for n in d['hsets']]
    return d,nodes,[(names.index(a),names.index(b)) for a,b in d['coverings']]
if __name__=='__main__':
    import sys
    d,z,e=read_cert(sys.argv[1]);K=int(sys.argv[2]) if len(sys.argv)>2 else 3
    f=Fraction(d['E'])
    rows=endpoints(dict(E=mp.mpf(f.numerator)/f.denominator,fixed=[]),z,e,K,full=True)
    for m,i,j,b,v in rows[:24]:print(f'{m:.5g} {i}->{j} rev={b}',np.array2string(v,precision=10,suppress_small=True),flush=True)
