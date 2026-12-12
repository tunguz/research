from gen59 import *
diags=[list(map(int,l.split()))[16:]for l in open('gs')]
def checkgraphs():
 from collections import Counter
 stats=Counter()
 for i,d in enumerate(diags):
    if len(d)!=15:continue
    a=find((),d)
    stats[bool(a)]+=1
    if i%250==0:print(i,stats,flush=True)
 print(stats)
if __name__=='__main__':checkgraphs()
