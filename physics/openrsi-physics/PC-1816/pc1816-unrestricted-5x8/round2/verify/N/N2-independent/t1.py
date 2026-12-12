import time, sys, numpy as np
from mylib import Cfg, PointOracle, column_generation
t=time.time()
c=Cfg('e57',[0,1,10,12,14]); print('rays',len(c.R),'lines',len(c.S),'words',c.nb, time.time()-t)
o=PointOracle(c, np.eye(3))
r=column_generation(o, seconds=120, log=sys.stdout, price_seconds=60)
print({k:v for k,v in r.items() if not k.startswith('_')})
