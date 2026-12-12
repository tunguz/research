import time, numpy as np
from mylib import Cfg
from wmodel import WModel, gellmann
for lib, idx in [('e57',[0,1,10,12,14]), ('e57',[10,11,12,14,16,19])]:
    c=Cfg(lib, idx)
    t=time.time(); wm=WModel(c, with_t=True); print('build', time.time()-t)
    t=time.time(); print(wm.max_lmin()[:2], time.time()-t)
    wm2=WModel(c)
    for D in gellmann()[:2]:
        t=time.time(); s,v,G=wm2.support(D); print(s, v, time.time()-t)
