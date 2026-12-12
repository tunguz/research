from testspec import *
import sys
import warnings
warnings.filterwarnings('ignore')
def genfile(paths):
 for f in paths:
    for line in open(f):
       if not line.startswith('w '):continue
       w,i,*terms=line.split()
       p=tuple(sorted(split(list(map(int,terms)),3)))
       yield int(i),p
if __name__=='__main__':
 ids=sorted(set(genfile(sys.argv[1:])))
 print('patterns',len(ids))
 bad=0
 for i,p in ids:
    t=find(p,diags[i])
    if t:continue
    bad+=1;print('open',i,p,flush=True)
 print('failed',bad)
