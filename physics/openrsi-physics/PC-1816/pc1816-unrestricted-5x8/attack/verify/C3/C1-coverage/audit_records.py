"""Audit: which configs in each cfg_*.json have records in the res_*.jsonl / m7_batch files.
Read-only on the families folder."""
import json, os, glob, collections, sys
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
D = os.path.join(FAM, 'data')
recs = collections.defaultdict(list)
for p in sorted(glob.glob(os.path.join(D, '*.jsonl'))):
    for l in open(p):
        try:
            r = json.loads(l)
        except Exception:
            continue
        recs[r['name']].append((os.path.basename(p), r))
print('record files:', sorted({os.path.basename(p) for p in glob.glob(os.path.join(D, '*.jsonl'))}))
allnames = set()
for p in sorted(glob.glob(os.path.join(D, 'cfg_*.json'))):
    cf = json.load(open(p))
    names = [c['name'] for c in cf]
    allnames |= set(names)
    have = [n for n in names if n in recs]
    variants = collections.Counter(n.split(':', 1)[1].split('_')[0] if not n.startswith('mubF') else n.split(':')[0] for n in names)
    print('%-28s configs %5d  with records %5d  dup-names %d  variants %s' % (os.path.basename(p), len(names), len(have), len(names) - len(set(names)), dict(variants)))
# record names not in any cfg file
extra = [n for n in recs if n not in allnames]
print('record names not in any cfg file:', len(extra), extra[:10])
# verdict/status tabulation
st = collections.Counter()
for n, lst in recs.items():
    for f, r in lst:
        if 'error' in r:
            st[('error', f, r['error'][:60])] += 1
        if 'verdict' in r:
            st[('verdict', r['verdict'][:40], 'sub=' + str(r.get('W_sub_status')), 'full=' + str(r.get('W_status')))] += 1
for k, v in sorted(st.items(), key=lambda t: str(t)):
    print(v, k)
