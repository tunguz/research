#!/usr/bin/env python3
"""Try B1's exact engine on provisional (numerically rejected) cores of a loop state, most-hit first.
Certificates that pass B1's standalone checker are written to CERT_DIR/prov_certs/ (tag MP<k>);
results are appended to certify_prov.jsonl.  These certificates are reported separately; they are not
fed back into the running loop.
usage: certify_prov.py STATE_JSON [--max 20] [--budget 120] [--max-D 8] [--pf-max-D 10] [--minutes 30]
"""
import argparse, collections, json, os, time
import m1util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--max', type=int, default=20)
    ap.add_argument('--budget', type=float, default=120.0)
    ap.add_argument('--max-D', type=int, default=8)
    ap.add_argument('--pf-max-D', type=int, default=10)
    ap.add_argument('--minutes', type=float, default=30.0)
    ap.add_argument('--out', default=os.path.join(U.HERE, 'certify_prov.jsonl'))
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates', 'prov_certs'))
    a = ap.parse_args()
    import exact_engine as E
    import check_certificates as CK
    os.makedirs(a.cert_dir, exist_ok=True)
    st = json.load(open(a.state))
    hits = collections.Counter(li['prov'] for li in st.get('prov_lazy_images', []))
    done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            done.add(json.loads(line)['prov'])
    order = sorted(range(len(st['provisional'])), key=lambda k: (-hits[k], k))
    t0 = time.time()
    n = 0
    for k in order:
        if k in done or n >= a.max or time.time() - t0 > 60 * a.minutes:
            continue
        pr = st['provisional'][k]
        if pr.get('reason') != 'no exact certificate':
            continue
        C = U.edges_from_json(pr['blocked'])
        t = time.time()
        cert = E.certify(st['P'], C, allow_distinct=True, max_D=a.max_D, budget=a.budget, time_limit=60,
                         pf_max_D=a.pf_max_D)
        rec = {'prov': k, 'edges': len(C), 'settings': U.nparts(C), 'hits': hits[k], 'seconds': round(time.time() - t, 1),
               'certified': False}
        if cert is not None:
            cert = json.loads(json.dumps(cert))
            cert['source'] = {'tag': 'MP', 'core_index': k}
            CK.check_certificate(cert, {'MP': [pp['blocked'] for pp in st['provisional']]})
            fn = os.path.join(a.cert_dir, f'MP_core{k:04d}.json')
            json.dump(cert, open(fn, 'w'))
            rec.update({'certified': True, 'method': cert['method'], 'degree': cert.get('positivstellensatz', {}).get('degree'),
                        'distinct_rays': bool(cert['assumptions'].get('distinct_rays')), 'file': os.path.relpath(fn, U.HERE)})
        with open(a.out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(json.dumps(rec), flush=True)
        n += 1


if __name__ == '__main__':
    main()
