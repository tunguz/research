#!/usr/bin/env python3
"""Independent exact re-check of claim Z6 (Z6c classes).

1. Recover every seed column of seeds_eis21.json as an exact projector over
   Q(omega) (rounding n*P and verifying P^2 = P exactly), check each seed is an
   orthonormal basis exactly.
2. Rebuild all 400 Z6c configurations exactly: std basis + {D O : D in <diag(1,
   z^a, z^b)>}, z = exp(i pi/3) = 1 + omega, from the name's generator (a, b).
   Match each one to the stored floats of cfg_eis.json (as sets of bases) and
   check the copies in cfg_queue1/2.json are identical.
3. m = number of distinct bases (exact).
4. Exact unitary+antiunitary invariants -> groups; exact monomial(+conj) map
   search inside each group.  If every group is one monomial class, the
   monomial classes coincide with the unitary/antiunitary classes.
5. Compare with round2/phasecopy/data/z6c_classes.json (read as data only).
Writes classes_exact.json.
"""
import collections
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qw_exact as Q  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
TRACK = os.path.join(ROOT, 'round2', 'phasecopy', 'data', 'z6c_classes.json')


def log(*a):
    print(*a, flush=True)


def load_float_config(spec):
    return [[[complex(*z) for z in v] for v in B] for B in spec]


def match_float_to_exact(al_float, al_exact, tol=1e-8):
    """Every stored basis must equal (as a set of rays) one exact basis, and every
    exact basis must be hit.  Returns (ok, max deviation)."""
    hit = set()
    maxdev = 0.0
    exact_float = [[[[Q.qc(z) for z in row] for row in P] for P in B] for B in al_exact]
    for Bf in al_float:
        Pf = [Q.float_proj(v) for v in Bf]
        found = None
        for bi, Be in enumerate(exact_float):
            ok = True
            devs = []
            for P in Pf:
                best = min(max(abs(P[i][j] - E[i][j]) for i in range(3) for j in range(3)) for E in Be)
                devs.append(best)
                if best > tol:
                    ok = False
                    break
            if ok:
                found = bi
                maxdev = max(maxdev, max(devs))
                break
        if found is None:
            return False, None
        hit.add(found)
    return hit == set(range(len(al_exact))), maxdev


def main():
    t0 = time.time()
    seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json')))
    seedP = []
    for si, s in enumerate(seeds):
        M = [[complex(*z) for z in row] for row in s['matrix']]
        cols = []
        for j in range(3):
            v = [M[i][j] for i in range(3)]
            P, dev = Q.exact_proj_from_float(v)
            assert P is not None, (si, j)
            assert dev < 1e-9, (si, j, dev)
            cols.append(P)
        # exact orthonormality of the seed basis
        for a in range(3):
            for b in range(3):
                if a != b:
                    Z = Q.mat_mul(cols[a], cols[b])
                    assert all(z == Q.ZERO for row in Z for z in row), (si, a, b)
        S = [[Q.qadd(Q.qadd(cols[0][i][j], cols[1][i][j]), cols[2][i][j]) for j in range(3)] for i in range(3)]
        assert all(S[i][j] == (Q.ONE if i == j else Q.ZERO) for i in range(3) for j in range(3)), si
        seedP.append(cols)
    log('seeds', len(seedP), 'recovered exactly; %.1fs' % (time.time() - t0))

    STD = [Q.std_proj(k) for k in range(3)]
    cfg_eis = json.load(open(os.path.join(FAM, 'data', 'cfg_eis.json')))
    z6 = [c for c in cfg_eis if ':Z6c_' in c['name']]
    assert len(z6) == 400, len(z6)
    names = [c['name'] for c in z6]
    assert len(set(names)) == 400
    rows = []
    maxdev_all = 0.0
    for c in z6:
        nm = c['name']
        sname, var = nm.split(':')
        si = int(sname.split('_')[1])
        assert si == c['seed_index']
        k = int(sname.split('_')[0][3:])
        assert k == seeds[si]['k']
        gen = var.split('_')[1]
        a, b = int(gen[0]), int(gen[1])
        order = int(var.split('_o')[1])
        H = sorted({((t * a) % 6, (t * b) % 6) for t in range(6)})
        assert len(H) == order, (nm, H)
        al = [list(STD)]
        for e1, e2 in H:
            d = (Q.ONE, Q.qpow(Q.ZETA, e1), Q.qpow(Q.ZETA, e2))
            al.append([Q.conj_diag(P, d) for P in seedP[si]])
        ald = Q.distinct(al)
        ok, dev = match_float_to_exact(load_float_config(c['alice']), ald)
        assert ok, nm
        maxdev_all = max(maxdev_all, dev)
        rows.append({'name': nm, 'seed': si, 'k': k, 'gen': [a, b], 'order': order, 'm': len(ald), 'al': ald,
                     'n_listed': len(c['alice'])})
    log('400 configurations rebuilt exactly and matched to cfg_eis.json floats (max dev %.2e); %.1fs'
        % (maxdev_all, time.time() - t0))

    # queue copies
    byname = {c['name']: c for c in z6}
    qinfo = {}
    for qf in ('cfg_queue1.json', 'cfg_queue2.json'):
        qq = [c for c in json.load(open(os.path.join(FAM, 'data', qf))) if ':Z6c_' in c['name']]
        same = sum(1 for c in qq if c['name'] in byname and c['alice'] == byname[c['name']]['alice'])
        qinfo[qf] = {'z6c_entries': len(qq), 'identical_to_cfg_eis': same,
                     'distinct_names': len({c['name'] for c in qq})}
    log('queue copies', qinfo)

    mcount = collections.Counter((r['order'], r['m']) for r in rows)
    log('(order, m) counts', sorted(mcount.items()))

    # invariants
    inv_of = []
    for i, r in enumerate(rows):
        inv_of.append(Q.invariants(r['al']))
    groups = collections.OrderedDict()
    for i, inv in enumerate(inv_of):
        groups.setdefault(inv, []).append(i)
    log('distinct exact unitary/antiunitary invariants:', len(groups), '%.1fs' % (time.time() - t0))

    # monomial classes inside each invariant group
    classes = []          # list of dicts
    split_groups = []
    for inv, idx in groups.items():
        local = []
        for i in idx:
            placed = False
            for cl in local:
                rep = cl['rep']
                mp = Q.find_monomial(rows[rep]['al'], rows[i]['al'])
                if mp is not None:
                    cl['members'].append(i)
                    cl['maps'][rows[i]['name']] = mp
                    placed = True
                    break
            if not placed:
                local.append({'rep': i, 'members': [i], 'maps': {rows[i]['name']: 'identity'}})
        if len(local) > 1:
            split_groups.append([[rows[j]['name'] for j in cl['members']] for cl in local])
        classes.extend(local)
    log('monomial(+conj) classes:', len(classes), '; invariant groups containing >1 monomial class:',
        len(split_groups), '%.1fs' % (time.time() - t0))

    # verify every found map exactly once more (independent of the search loop)
    for cl in classes:
        rep = rows[cl['rep']]
        for j in cl['members']:
            if j == cl['rep']:
                continue
            mp = cl['maps'][rows[j]['name']]
            d1 = (Q.Fr(mp['d1'][0]), Q.Fr(mp['d1'][1]))
            d2 = (Q.Fr(mp['d2'][0]), Q.Fr(mp['d2'][1]))
            assert Q.qnorm(d1) == 1 and Q.qnorm(d2) == 1
            d = (Q.ONE, d1, d2)
            img = [[Q.conj_diag(Q.perm_conj(P, mp['perm'], mp['conj']), d) for P in X] for X in rep['al']]
            assert Q.config_key(img) == Q.config_key(rows[j]['al']), rows[j]['name']

    # compare with the track's partition
    track = json.load(open(TRACK))
    tpart = sorted(sorted(c['members']) for c in track)
    mpart = sorted(sorted(rows[j]['name'] for j in cl['members']) for cl in classes)
    same_partition = (tpart == mpart)
    tm = {mem: c['m'] for c in track for mem in c['members']}
    m_agree = all(tm[r['name']] == r['m'] for r in rows)
    log('partition identical to track z6c_classes.json:', same_partition, '; m agrees for all 400:', m_agree)

    # phases needed by the maps: are they all sixth roots of unity?
    sixth = set()
    for e in range(6):
        sixth.add(Q.qpow(Q.ZETA, e))
    nonroot = 0
    for cl in classes:
        for nm, mp in cl['maps'].items():
            if mp == 'identity':
                continue
            for key in ('d1', 'd2'):
                z = (Q.Fr(mp[key][0]), Q.Fr(mp[key][1]))
                if z not in sixth:
                    nonroot += 1
    log('map phases that are not sixth roots of unity:', nonroot)

    out_classes = []
    for ci, cl in enumerate(classes):
        r = rows[cl['rep']]
        out_classes.append({'rep': r['name'], 'k': r['k'], 'order': r['order'], 'm': r['m'],
                            'members': [rows[j]['name'] for j in cl['members']], 'maps': cl['maps']})
    summ = collections.Counter((c['m'], c['order']) for c in out_classes)
    res = {
        'n_configs': len(rows), 'max_float_dev': maxdev_all, 'queue_copies': qinfo,
        'order_m_counts': {'%s|%s' % k: v for k, v in sorted(mcount.items())},
        'n_invariant_groups': len(groups), 'n_monomial_classes': len(classes),
        'invariant_groups_with_several_monomial_classes': split_groups,
        'same_partition_as_track': same_partition, 'm_agrees_with_track': m_agree,
        'class_counts_by_m_order': {'m%d_o%d' % k: v for k, v in sorted(summ.items())},
        'configs_by_m': dict(collections.Counter(r['m'] for r in rows)),
        'classes': out_classes, 'time_s': time.time() - t0,
    }
    json.dump(res, open(os.path.join(HERE, 'classes_exact.json'), 'w'), indent=1)
    log('class counts by (m, order):', sorted(summ.items()))
    log('wrote classes_exact.json; %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
