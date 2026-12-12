import json, os, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)))
n=0; real=0; near=[]; bound=0
for f in ['num_prov_shard0.json','num_prov_shard1.json']:
    if not os.path.exists(f): continue
    d=json.load(open(f))
    for r in d['records']:
        n+=1; real+=r['realizable']
        if r['ratio_at_best']>1096.0: bound+=1
        if r['best_maxres']<1e-4 or r['ratio_at_best']<1000: near.append((r['label'],r['edges'],'%.2e'%r['best_maxres'],'%.1f'%r['ratio_at_best'],r['start_index']))
print('prov done',n,'of 141; realizable',real,'; best attempt at box boundary',bound)
for x in near: print('  near/interior:',x)
for f in ['num_pos_ctrl.json','num_exact_ctrl.json']:
    if os.path.exists(f):
        d=json.load(open(f)); rr=d['records']
        print(f, len(rr), 'realizable', sum(r['realizable'] for r in rr))
