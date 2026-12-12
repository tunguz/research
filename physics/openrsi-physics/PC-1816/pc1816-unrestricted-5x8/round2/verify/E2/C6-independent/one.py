import sys, json, time
sys.path.insert(0,'/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/E2/C6-independent')
import recheck
recs=[json.loads(l) for l in open(recheck.SRC+'lb7_pass1.jsonl')]
r=[r for r in recs if r['idx']==[0,1,10,11,12,13,16]][0]
out=recheck.job((r,200000))
print({k:v for k,v in out.items() if k not in ('viol',)})
