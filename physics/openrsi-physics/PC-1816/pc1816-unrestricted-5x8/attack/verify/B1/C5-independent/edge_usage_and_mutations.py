#!/usr/bin/env python3
"""(1) Edge-usage audit: which core edges does each certificate actually need?  A certificate
whose needed edges form a PROPER subset of the saved core would certify a proper subgraph;
for cores claimed numerically minimal that would be a soundness red flag.
(2) Independent mutation suite (different from test_checker_negative.py): every mutation below is
designed to break the proof; both the independent checker and the track checker are run on it.
A mutation accepted by a checker is recorded (and then inspected by hand for validity).
"""
import copy
import json
import os
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
sys.path.insert(0, HERE)
import indep_checker as IC  # noqa: E402

sys.path.insert(1, CERT)
import check_certificates as TC  # noqa: E402  (track checker, tested here, not used for our verdicts)


def vt(x):
    return (int(x[0]), int(x[1]))


def needed_edges(cert):
    facts = {f['id']: f for f in cert['facts']}
    need_f = set()
    if cert['method'] == 'combinatorial':
        c = cert['contradiction']
        for key in ('prop', 'rel', 'fact'):
            if key in c:
                need_f.add(c[key])
    else:
        exprs = {vt(s['v']): s for s in cert['expressions']}
        used_res = {m['residual'] for m in cert['positivstellensatz']['multipliers'] if m['poly']}
        need_v = []
        for k in used_res:
            r = cert['residuals'][k]
            need_f.add(r['rel'])
            need_v += [vt(r['a']), vt(r['b'])]
        seen = set()
        while need_v:
            v = need_v.pop()
            if v in seen:
                continue
            seen.add(v)
            s = exprs[v]
            if s['rule'] == 'PROPX':
                need_f.add(s['prop'])
                need_v.append(vt(s['w']))
            elif s['rule'] == 'CROSS':
                need_f.update(s['rels'])
                need_v += [vt(w) for w in s['w']]
    stack = list(need_f)
    while stack:
        fid = stack.pop()
        f = facts[fid]
        more = list(f['premises'])
        if f['rule'] == 'perp' and f['indep']['kind'] == 'rel':
            more.append(f['indep']['fact'])
        for q in more:
            if q not in need_f:
                need_f.add(q)
                stack.append(q)
    used = {frozenset([vt(facts[i]['a']), vt(facts[i]['b'])]) for i in need_f if facts[i]['rule'] == 'edge'}
    allE = {frozenset([vt(u), vt(w)]) for u, w in cert['edges']}
    return used, allE


def mutations(cert, rng):
    out = []
    P = cert['P']
    if cert['method'] == 'algebraic':
        # M1 reference moved
        c = copy.deepcopy(cert); c['reference'] = (cert['reference'] + 1) % P
        out.append(('reference moved', c))
        # M2 expressions reordered: last derived expression first (source used before defined)
        idx = [i for i, s in enumerate(cert['expressions']) if s['rule'] != 'REF']
        if len(idx) >= 2:
            c = copy.deepcopy(cert); e = c['expressions'].pop(idx[-1]); c['expressions'].insert(0, e)
            out.append(('expression order broken', c))
        # M3 a multiplier deleted
        if len(cert['positivstellensatz']['multipliers']) >= 1:
            c = copy.deepcopy(cert)
            c['positivstellensatz']['multipliers'].pop(rng.randrange(len(c['positivstellensatz']['multipliers'])))
            out.append(('multiplier deleted', c))
        # M4 re/im swapped on one multiplier
        if cert['positivstellensatz']['multipliers']:
            c = copy.deepcopy(cert)
            m = rng.choice(c['positivstellensatz']['multipliers']); m['part'] = 'im' if m['part'] == 're' else 're'
            out.append(('multiplier part swapped', c))
        # M5 a strictly positive term made merely nonnegative (multiply by a square atom)
        c = copy.deepcopy(cert)
        strict = [t for t in c['positivstellensatz']['terms'] if not any(a.startswith('sq') for a in t['atoms'])]
        rng.choice(strict)['atoms'].append('sq3')
        out.append(('strict term times sq3', c))
        # M6 one removed positive atom dropped (or added) in an expression
        der = [i for i, s in enumerate(cert['expressions']) if s['rule'] != 'REF']
        if der:
            c = copy.deepcopy(cert); s = c['expressions'][rng.choice(der)]
            if s.get('removed'):
                s['removed'] = s['removed'][1:]
            else:
                s['removed'] = ['d0']
            out.append(('expression removed-atoms changed', c))
        # M7 residual exponent changed (keeps poly)
        c = copy.deepcopy(cert); r = rng.choice(c['residuals']); r['m'] += 1
        out.append(('residual exponent changed', c))
        # M8 residual polynomial scaled by 2 together with its multipliers by 1/2
        c = copy.deepcopy(cert); k = rng.randrange(len(c['residuals']))
        c['residuals'][k]['poly'] = [[t[0], str(2 * IC.Fraction(t[1])), str(2 * IC.Fraction(t[2]) if len(t) > 2 else 0)]
                                     for t in c['residuals'][k]['poly']]
        for m in c['positivstellensatz']['multipliers']:
            if m['residual'] == k:
                m['poly'] = [[mu, str(IC.Fraction(v) / 2)] for mu, v in m['poly']]
        out.append(('residual x2, multiplier /2', c))
        # M9 PROPX exponent sign flipped (and orientation swapped to keep the fact matching)
        pidx = [i for i, s in enumerate(cert['expressions']) if s['rule'] == 'PROPX' and s['k'] != 0]
        if pidx:
            c = copy.deepcopy(cert); s = c['expressions'][rng.choice(pidx)]
            f = next(f for f in c['facts'] if f['id'] == s['prop'])
            f['k'] = -f['k']; s['k'] = -s['k']
            out.append(('PROP exponent negated consistently', c))
        # M10 phase_fix cleared where set
        if cert.get('phase_fix'):
            c = copy.deepcopy(cert); c['phase_fix'] = False
            out.append(('phase_fix cleared', c))
        # M11 CROSS exponent changed in both expression and the underlying REL fact
        cidx = [i for i, s in enumerate(cert['expressions']) if s['rule'] == 'CROSS']
        if cidx:
            c = copy.deepcopy(cert); s = c['expressions'][rng.choice(cidx)]
            j = rng.randrange(2)
            f = next(f for f in c['facts'] if f['id'] == s['rels'][j])
            if f['rule'] in ('setting', 'edge'):
                f['m'] += 1; s['m'][j] += 1
                out.append(('CROSS base-fact exponent changed', c))
    # combinatorial/fact-level mutations (both methods)
    # F1 a setting fact moved across settings
    sf = [f for f in cert['facts'] if f['rule'] == 'setting']
    if sf and P >= 2:
        c = copy.deepcopy(cert); fid0 = rng.choice(sf)['id']; f = next(g for g in c['facts'] if g['id'] == fid0)
        f['b'] = [(f['b'][0] + 1) % P, f['b'][1]]
        out.append(('setting fact across settings', c))
    # F2 an edge fact redirected to a non-edge pair
    ef = [f for f in cert['facts'] if f['rule'] == 'edge']
    if ef:
        c = copy.deepcopy(cert); fid0 = rng.choice(ef)['id']; f = next(g for g in c['facts'] if g['id'] == fid0)
        E = {frozenset([vt(u), vt(w)]) for u, w in c['edges']}
        for cand in [(x, i) for x in range(P) for i in range(3)]:
            if cand[0] != vt(f['a'])[0] and frozenset([vt(f['a']), cand]) not in E:
                f['b'] = list(cand); break
        out.append(('edge fact on non-edge', c))
    # F3 perp fact: independence switched to distinct_rays (only legal with flag and j == 0)
    pf = [f for f in cert['facts'] if f['rule'] == 'perp' and f['indep']['kind'] == 'rel']
    if pf and not cert['assumptions'].get('distinct_rays'):
        c = copy.deepcopy(cert); fid0 = rng.choice(pf)['id']; f = next(g for g in c['facts'] if g['id'] == fid0)
        f['indep'] = {'kind': 'distinct_rays'}
        out.append(('perp independence -> distinct_rays w/o flag', c))
    # F4 perp exponent j shifted
    pf = [f for f in cert['facts'] if f['rule'] == 'perp']
    if pf:
        c = copy.deepcopy(cert); fid0 = rng.choice(pf)['id']; f = next(g for g in c['facts'] if g['id'] == fid0)
        f['j'] += 1
        out.append(('perp j shifted', c))
    # F5 transfer conclusion exponent shifted
    tf = [f for f in cert['facts'] if f['rule'] == 'transfer']
    if tf:
        c = copy.deepcopy(cert); fid0 = rng.choice(tf)['id']; f = next(g for g in c['facts'] if g['id'] == fid0)
        f['m'] -= 1
        out.append(('transfer exponent shifted', c))
    # F6 premise pointing to a later fact (order violation): swap first derived fact to the end
    df = [i for i, f in enumerate(cert['facts']) if f['premises']]
    if df:
        c = copy.deepcopy(cert); f = c['facts'].pop(df[0]); c['facts'].append(f)
        # the moved fact is now after facts that may use it
        out.append(('fact order broken', c))
    # F7 an UNUSED-or-used edge dropped while keeping source (edge-set must match saved core)
    c = copy.deepcopy(cert); c['edges'] = c['edges'][1:]
    out.append(('edge list truncated (source kept)', c))
    if cert['method'] == 'combinatorial':
        # C1 contradiction pointed at a different fact pair
        cc = cert['contradiction']
        if cc['rule'] == 'positivity':
            c = copy.deepcopy(cert)
            rels = [f['id'] for f in cert['facts'] if f['type'] == 'REL' and f['id'] != cc['rel']]
            c['contradiction']['rel'] = rng.choice(rels)
            out.append(('contradiction rel swapped', c))
        c = copy.deepcopy(cert); c['contradiction'] = {'rule': 'self_orthogonal',
                                                       'fact': rng.choice([f['id'] for f in cert['facts']])}
        out.append(('fake self-orthogonality', c))
    return out


def run(checker, cert, cores):
    try:
        if checker == 'indep':
            IC.check(cert, cores)
        else:
            TC.check_certificate(cert, cores)
        return True
    except Exception:
        return False


def main():
    cores = {
        'P4': json.load(open(CERT + '/../../../nonmax/results/cegar_P4B11_state.json'))['cores'],
        'P5': json.load(open(CERT + '/../../../nonmax/results/cegar_B8_state.json'))['cores'],
        'X4': json.load(open(CERT + '/exact_cegar_X4_state.json'))['cores'],
        'X5': json.load(open(CERT + '/exact_cegar_X5_state.json'))['cores'],
    }
    rng = random.Random(20261206)
    files = sorted(f for f in os.listdir(CERT + '/certificates') if f.endswith('.json'))
    usage = []
    accepted = {'indep': [], 'track': []}
    total = 0
    bytype = {}
    for fn in files:
        cert = json.load(open(os.path.join(CERT, 'certificates', fn)))
        used, allE = needed_edges(cert)
        usage.append({'file': fn, 'core_edges': len(allE), 'needed_edges': len(used),
                      'unused': sorted([sorted(map(list, e)) for e in allE - used]),
                      'needed_not_in_core': len(used - allE)})
        assert run('indep', cert, cores) and run('track', cert, cores), fn
        for name, mut in mutations(cert, rng):
            total += 1
            bytype[name] = bytype.get(name, 0) + 1
            for ch in ('indep', 'track'):
                if run(ch, mut, cores):
                    accepted[ch].append((fn, name))
    json.dump({'usage': usage}, open(os.path.join(HERE, 'edge_usage.json'), 'w'), indent=1)
    short = [u for u in usage if u['needed_edges'] < u['core_edges']]
    print(json.dumps({'certificates': len(files), 'certs_with_unneeded_core_edges': len(short),
                      'examples': short[:10]}))
    res = {'mutations': total, 'by_type': bytype, 'accepted_by_indep': accepted['indep'],
           'accepted_by_track': accepted['track']}
    json.dump(res, open(os.path.join(HERE, 'mutation_results.json'), 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
