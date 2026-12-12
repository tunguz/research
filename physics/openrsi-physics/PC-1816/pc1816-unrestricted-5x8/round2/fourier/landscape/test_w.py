import time, numpy as np
from fl_common import *
S=Setup()
L=gellmann()
t=time.time()
P=GProblem(S)
for w in range(NW): P.add_word(w)
print('built %.1fs'%(time.time()-t))
for k in [7,6,0]:
    for sgn in (1,-1):
        t=time.time()
        st,G,obj,sol=P.solve(D=-sgn*L[k])
        print(k,sgn,st,'support %.10f'%(-obj),'eig',np.round(np.linalg.eigvalsh(G),6),'%.1fs'%(time.time()-t))
