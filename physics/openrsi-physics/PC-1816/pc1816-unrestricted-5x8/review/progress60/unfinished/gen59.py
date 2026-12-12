from verify59 import *
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
def find(p,base=None):
    rows=constraints(p,base)
    R=[];C=[];V=[];b=[]
    for k,(v,s,h) in enumerate(rows):
        b.append(h)
        for i in v:
           R.append(i);C.append(k);V.append(-s)
    A=sp.coo_matrix((V,(R,C)),shape=(1+max(R),len(rows))).tocsc()
    m,n=A.shape
    sol=linprog(np.ones(n),A_ub=sp.vstack((A,np.array(b).reshape(1,n))).tocsc(),b_ub=[0]*m+[-1],method='highs', options={'threads':1})
    if not sol.success:return None
    f=[(int(i),Fraction(float(sol.x[i])).limit_denominator(50000))for i in np.where(sol.x>1e-8)[0]]
    scale=lcm(*(v.denominator for i,v in f))
    ans=[(i,int(scale*v))for i,v in f]
    reject(p,ans,base)
    return ans
def save(patterns,file):
    data=[];missing=[]
    for p in sorted(patterns):
        a=find(p)
        if not a:missing.append(p);continue
        data.append((sum(p,()),a))
    print('certified',len(data),'maxlen',max((len(e)for p,e in data),default=0),'failed',len(missing))
    if missing:print('fail',missing[0])
    open(file,'w').write('[\n'+',\n'.join(json.dumps(row,separators=(',',':')) for row in data)+'\n]\n')
if __name__=='__main__':
    if len(sys.argv)==1:
       from wg import read
       save(read(),'partial.json')
    else:save(load(sys.argv[1])[0],'inequalities.json')
