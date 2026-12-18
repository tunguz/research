"""CERTIFIED: uniform-in-tau nondegeneracy of the limiting level function on bands of levels.

For a band [tau_a, tau_b] put g_a = pi omega(tau_a), g_b = pi omega(tau_b), omega = (4 tau/15)^(1/4).
Imported (WRITTEN ARGUMENT, BOUNDED_DEFICIT.md (24)): H(d0, phi) is strictly decreasing in phi on
(0, pi/2]; the limiting quarter circle at level tau is the graph of a function of d0 over
[d_min(tau), d_max(tau)]; d_min and d_max increase with tau.  So the quarter circles of the band
lie over D = [d_min(tau_a) - 0.002, d_max(tau_b) + 0.002] (d_min, d_max are enclosed to 1e-10 by
limit_cert.py, far inside the 0.002 margin).

Strip method (all enclosures with the validated flow of arb_flow.py, via limit_cert.evaluate):
  * D is cut into strips [u, v] of width <= 0.01.  For each strip two edge values phi_lo, phi_hi
    are certified by  H([u, v], phi_lo) > g_b  (or phi_lo = 0) and  H([u, v], phi_hi) < g_a  (or
    phi_hi = pi/2), using the mean-value form in d0.  By the monotonicity in phi, every level point
    of every tau in the band over [u, v] has phi_lo < phi < phi_hi.
  * [u, v] x [phi_lo, phi_hi] is covered by boxes of phi-width <= 0.06.  On each box: if the
    enclosure of H misses [g_a, g_b] the box is DISCARDED (no level point of the band in it);
    otherwise it is CERTIFIED when |grad H| >= sqrt(min|H_d|^2 + min|H_phi|^2) > 0 on it, and
    split in four otherwise (also when a zero cannot be isolated), up to a maximum depth; a box at
    the maximum depth that is neither discarded nor certified is a FAILURE.
  * --repair: a second pass re-covers every failed box with a larger maximum depth.
If no failure remains, then for EVERY tau in the band the quarter circle lies in the union of the
certified boxes, on which |grad H| >= m_band, hence |grad tau_inf| = (15/pi) omega^3 |grad H| >=
(15/pi) omega(tau_a)^3 m_band.  The boxes also record whether H_d > 0 (the level curves are then
graphs over phi) and the signs of
    J_rho = rho_phi H_d - rho_d H_phi,   J_eta = eta_phi H_d - eta_d H_phi,
which are H_d times the derivatives of rho = log(sigma_R/sigma_L) and eta = h^2 along the level
curves (phi increasing).  J_rho < 0 (and H_d > 0) on every certified box with phi below phi_rho
certifies that rho = p(1) - p(-1) (sigma = 2 e^p at each axis) is a strictly monotone slice
coordinate on that part of every quarter circle of the band.  J_eta < 0 on every certified box with
phi above phi_eta does the same for h^2 near the Kerr vertex.  phi_eta < phi_rho means that the two
kinds of chart overlap and cover each quarter circle.

Run:  python -B limit_band.py SCRATCH [--jobs 3] [--bands 0,1,...]
      python -B limit_band.py SCRATCH --repair SCRATCH/limit_band_boxes.json [--depth 8]
Writes limit_band_table.txt here (override with LIMIT_BAND_TABLE) and the boxes to SCRATCH.
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from limit_cert import Box, evaluate, fp_zeros, fp_R0, fp_H, PI  # noqa: E402
from arb_flow import arb, ctx  # noqa: E402
from scipy.optimize import brentq  # noqa: E402

BANDS = [('3.8', '4'), ('4', '4.25'), ('4.25', '4.5'), ('4.5', '5'), ('5', '6'), ('6', '8'), ('8', '10'),
         ('10', '12.5'), ('12.5', '15'), ('15', '17.5'), ('17.5', '20'), ('20', '25'), ('25', '30'), ('30', '35'),
         ('35', '40'), ('40', '50'), ('50', '60'), ('60', '64')]


def dmin_dmax(tau_f):
    goal = math.pi * (4 * tau_f / 15) ** 0.25
    dmin = brentq(lambda d: fp_H(d, 0.0)[0] - goal, -0.999999, 0.99, xtol=1e-14)
    dmax = brentq(lambda d: fp_R0(d) - goal, -0.999999, 0.99, xtol=1e-14)
    return dmin, dmax


def Phi_fp(tau_f):
    """Floating d0 -> phi on the level curve (0 if the curve does not reach this d0 from below,
    pi/2 if it does not reach it from above), using H decreasing in phi (BOUNDED_DEFICIT (24))."""
    goal = math.pi * (4 * tau_f / 15) ** 0.25

    def f(d):
        if fp_H(d, 0.0)[0] <= goal:
            return 0.0
        if fp_R0(d) >= goal:
            return math.pi / 2
        return brentq(lambda p: fp_H(d, p)[0] - goal, 0.0, math.pi / 2, xtol=1e-12)
    return f


def _ev(dl, dh, a, b):
    mid, w = 0.5 * (dl + dh), 0.5 * (dh - dl) * (1 + 1e-12)
    Rend = fp_R0(min(dh + 0.05, 0.995)) + 0.3
    g = fp_zeros(dl, sorted({a, b})) + fp_zeros(dh, sorted({a, b}))
    return evaluate(Box(arb(mid), w, Rend), a, b, guesses=g), mid, w, Rend


def edge_H(dl, dh, phi):
    """Enclosure (lo, hi) of H on [dl, dh] x {phi}: direct and mean-value form, intersected."""
    e, mid, w, Rend = _ev(dl, dh, phi, phi)
    ec = evaluate(Box(arb(mid), 0.0, Rend), phi, phi)
    Hmv = ec['H'] + e['H_d'] * arb(0, w)
    return max(float(e['H'].lower()), float(Hmv.lower())), min(float(e['H'].upper()), float(Hmv.upper()))


def cover(dl, dh, a, b, depth, maxdepth, out, glo=None, ghi=None):
    """Certify |grad H| > 0 on [dl, dh] x [a, b], splitting on failure; appends records to out.
    If the goal interval [glo, ghi] (outward-rounded floats) is given, a box whose enclosure of H
    misses it is recorded as discarded: no level curve of the band meets it."""
    try:
        e = _ev(dl, dh, a, b)[0]
        if glo is not None and (float(e['H'].upper()) < glo or float(e['H'].lower()) > ghi):
            out.append(dict(d=[dl, dh], phi=[a, b], fail=False, disc=True))
            return
        lo_d = max(float(abs(e['H_d']).lower()), 0.0)
        lo_p = max(float(abs(e['H_phi']).lower()), 0.0)
        m = math.hypot(lo_d, lo_p) * (1 - 1e-12)          # rounded down
        ok = m > 0
    except (RuntimeError, IndexError, ValueError):
        ok = False
    if ok:
        Jr = e['rho_phi'] * e['H_d'] - e['rho_d'] * e['H_phi']
        Je = e['eta_phi'] * e['H_d'] - e['eta_d'] * e['H_phi']
        out.append(dict(d=[dl, dh], phi=[a, b], gradH_lo=m, Hd_pos=bool(e['H_d'].lower() > 0),
                        J_rho_neg=bool(Jr.upper() < 0), J_eta_neg=bool(Je.upper() < 0), fail=False))
        return
    if depth >= maxdepth:
        out.append(dict(d=[dl, dh], phi=[a, b], fail=True))
        return
    dm, pm = 0.5 * (dl + dh), 0.5 * (a + b)
    for u, v in ((dl, dm), (dm, dh)):
        for p, q in ((a, pm), (pm, b)):
            cover(u, v, p, q, depth + 1, maxdepth, out, glo, ghi)


def band_cert(ta, tb, wd=0.01, wphi=0.06, maxdepth=4):
    """Strip method: d0-strips D; certified phi-range [phi_lo, phi_hi] containing every level point
    of the band over D; certified gradient bounds on a cover of D x [phi_lo, phi_hi]."""
    t0 = time.time()
    om_a, om_b = (4 * arb(ta) / 15) ** arb('0.25'), (4 * arb(tb) / 15) ** arb('0.25')
    ga, gb = PI * om_a, PI * om_b
    ga_lo, gb_hi = float(ga.lower()) * (1 - 1e-15), float(gb.upper()) * (1 + 1e-15)
    dA, _ = dmin_dmax(float(ta))
    _, dB = dmin_dmax(float(tb))
    D0, D1 = dA - 0.002, min(dB + 0.002, 0.995)
    Pa, Pb = Phi_fp(float(ta)), Phi_fp(float(tb))
    ns = max(1, int(math.ceil((D1 - D0) / wd)))
    recs, edges_ok, nedge = [], True, 0
    for i in range(ns):
        u, v = D0 + (D1 - D0) * i / ns, D0 + (D1 - D0) * (i + 1) / ns
        # band points over [u, v] have phi in [Phi_b(u), Phi_a(v)] (Phi increasing in d0 and in -tau)
        plo, phi_ = Pb(u), Pa(v)
        pad = 0.02
        lo_ok = hi_ok = False
        for _ in range(10):
            a = max(plo - pad, 0.0)
            b = min(phi_ + pad, math.pi / 2)
            if not lo_ok:
                try:
                    lo_ok = a == 0.0 or edge_H(u, v, a)[0] > gb_hi
                except (RuntimeError, IndexError, ValueError):
                    lo_ok = False
                nedge += 1
            if not hi_ok:
                try:
                    hi_ok = b == math.pi / 2 or edge_H(u, v, b)[1] < ga_lo
                except (RuntimeError, IndexError, ValueError):
                    hi_ok = False
                nedge += 1
            if lo_ok and hi_ok:
                break
            pad *= 2
        edges_ok = edges_ok and lo_ok and hi_ok
        if not (lo_ok and hi_ok):
            recs.append(dict(d=[u, v], phi=[a, b], fail=True, edge=True))
        k = max(1, int(math.ceil((b - a) / wphi)))
        for j in range(k):
            cover(u, v, a + (b - a) * j / k, a + (b - a) * (j + 1) / k, 0, maxdepth, recs, ga_lo, gb_hi)
    cert = [r for r in recs if not r['fail'] and not r.get('disc')]
    fails = [r for r in recs if r['fail']]
    mband = min(c['gradH_lo'] for c in cert) if cert else 0.0
    bad_r = [c['phi'][0] for c in cert if not (c['J_rho_neg'] and c['Hd_pos'])]
    phi_rho = min(bad_r) if bad_r else math.pi / 2
    bad_e = [c['phi'][1] for c in cert if not c['J_eta_neg']]
    phi_eta = max(bad_e) if bad_e else 0.0
    return dict(band=[ta, tb], ok=(not fails) and edges_ok, certified=len(cert), discarded=nedge,
                failures=len(fails) + (0 if edges_ok else 1), min_gradH=mband,
                min_grad_tau=15 / math.pi * float(om_a.lower()) ** 3 * mband,
                Hd_pos_all=all(c['Hd_pos'] for c in cert), phi_rho=phi_rho, phi_eta=phi_eta,
                seconds=round(time.time() - t0, 1)), dict(cert=cert, fails=fails)


def repair(boxes_json, maxdepth=8, jobs=3, only=None):
    """Second pass: every failed box of a previous run (limit_band_boxes*.json) is covered again with a
    deeper subdivision.  A band becomes certified when all its failed boxes are repaired (edge failures
    are not repairable here and keep the band uncertified)."""
    data = json.load(open(boxes_json))
    tasks = []
    for k, item in enumerate(data):
        if only is not None and k not in only:
            continue
        for f in item['boxes'].get('fails', []):
            if not f.get('edge'):
                ta, tb = item['summary']['band']
                glo = float((PI * (4 * arb(ta) / 15) ** arb('0.25')).lower()) * (1 - 1e-15)
                ghi = float((PI * (4 * arb(tb) / 15) ** arb('0.25')).upper()) * (1 + 1e-15)
                tasks.append((k, f['d'][0], f['d'][1], f['phi'][0], f['phi'][1], maxdepth, glo, ghi))
    from multiprocessing import get_context
    with get_context('spawn').Pool(jobs) as pool:
        outs = pool.map(_repair_one, tasks, chunksize=1)
    for (k, *_), out in zip(tasks, outs):
        item = data[k]
        item['boxes'].setdefault('repaired', []).extend(out)
    for k, item in enumerate(data):
        s = item['summary']
        if 'error' in s or (only is not None and k not in only):
            continue
        fails = item['boxes'].get('fails', [])
        rep = item['boxes'].get('repaired', [])
        # edge failures: recorded explicitly, or (older runs) visible as summary failures beyond the box list
        edge_fail = any(f.get('edge') for f in fails) or s['failures'] > len(fails)
        still = [r for r in rep if r['fail']]
        good = [r for r in rep if not r['fail'] and not r.get('disc')]
        if fails:
            s['repaired_boxes'] = len(good)
            s['failures'] = len(still) + (1 if edge_fail else 0)
            s['ok'] = s['failures'] == 0
            if good:
                s['min_gradH'] = min(s['min_gradH'], min(r['gradH_lo'] for r in good))
                om_a = (4 * float(s['band'][0]) / 15) ** 0.25
                s['min_grad_tau'] = 15 / math.pi * om_a ** 3 * s['min_gradH'] * (1 - 1e-12)
                s['Hd_pos_all'] = s['Hd_pos_all'] and all(r['Hd_pos'] for r in good)
                bad_r = [r['phi'][0] for r in good if not (r['J_rho_neg'] and r['Hd_pos'])]
                if bad_r:
                    s['phi_rho'] = min(s['phi_rho'], min(bad_r))
                bad_e = [r['phi'][1] for r in good if not r['J_eta_neg']]
                if bad_e:
                    s['phi_eta'] = max(s['phi_eta'], max(bad_e))
            if still:
                s['phi_rho'] = min([s['phi_rho']] + [r['phi'][0] for r in still])
                s['phi_eta'] = max([s['phi_eta']] + [r['phi'][1] for r in still])
    return data


def _repair_one(args):
    k, dl, dh, a, b, maxdepth, glo, ghi = args
    out = []
    cover(dl, dh, a, b, 0, maxdepth, out, glo, ghi)
    return out


def _work(args):
    ta, tb, ms = args
    try:
        return band_cert(ta, tb, wd=ms)
    except Exception as err:
        return dict(band=[ta, tb], error=repr(err)), {}


def write_table(res, path):
    lines = ['# CERTIFIED band nondegeneracy (arb, prec %d bits), produced by limit_band.py' % ctx.prec,
             '# band | no failures | certified boxes | edge evaluations | failures | min|grad_(d0,phi) H| |'
             ' min|grad_(d0,phi) tau_inf| | H_d>0 on all certified boxes | phi_rho | phi_eta | charts overlap | s'
             ' | repaired boxes']
    for s, r in res:
        if 'error' in s:
            lines.append('[%s, %s]  ERROR %s' % (s['band'][0], s['band'][1], s['error']))
        else:
            lines.append('[%s, %s] | %s | %d | %d | %d | %.4g | %.4g | %s | %.4f | %.4f | %s | %s | %s' % (
                s['band'][0], s['band'][1], s['ok'], s['certified'], s['discarded'], s['failures'],
                s['min_gradH'], s['min_grad_tau'], s['Hd_pos_all'], s['phi_rho'], s['phi_eta'],
                s['phi_eta'] < s['phi_rho'], s['seconds'], s.get('repaired_boxes', 0)))
    txt = '\n'.join(lines) + '\n'
    with open(path, 'w') as fh:
        fh.write(txt)
    return txt


def main():
    scratch = sys.argv[1]
    if '--repair' in sys.argv:
        src_json = sys.argv[sys.argv.index('--repair') + 1]
        jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 3
        depth = int(sys.argv[sys.argv.index('--depth') + 1]) if '--depth' in sys.argv else 8
        only = None
        if '--only' in sys.argv:
            only = {int(i) for i in sys.argv[sys.argv.index('--only') + 1].split(',')}
        data = repair(src_json, depth, jobs, only)
        with open(os.path.join(scratch, 'limit_band_boxes_repaired.json'), 'w') as fh:
            json.dump(data, fh)
        print(write_table([(d['summary'], d['boxes']) for d in data],
                          os.environ.get('LIMIT_BAND_TABLE', os.path.join(HERE, 'limit_band_table.txt'))))
        return
    jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 3
    ms = float(sys.argv[sys.argv.index('--wd') + 1]) if '--wd' in sys.argv else 0.01
    bands = BANDS
    if '--bands' in sys.argv:
        bands = [BANDS[int(i)] for i in sys.argv[sys.argv.index('--bands') + 1].split(',')]
    from multiprocessing import get_context
    tag = os.environ.get('LIMIT_BAND_TAG', '')
    res = []
    # results are appended to a progress file as each band finishes (robust to time limits)
    with get_context('spawn').Pool(jobs) as pool, \
            open(os.path.join(scratch, 'limit_band_progress%s.jsonl' % tag), 'a') as prog:
        for s, r in pool.imap_unordered(_work, [(a, b, ms) for a, b in bands], chunksize=1):
            res.append((s, r))
            prog.write(json.dumps(s) + '\n')
            prog.flush()
    order = {b: i for i, b in enumerate(bands)}
    res.sort(key=lambda sr: order.get(tuple(sr[0]['band']), 0))
    with open(os.path.join(scratch, 'limit_band_boxes%s.json' % tag), 'w') as fh:
        json.dump([dict(summary=s, boxes=r) for s, r in res], fh)
    txt = write_table(res, os.environ.get('LIMIT_BAND_TABLE', os.path.join(HERE, 'limit_band_table.txt')))
    print(txt)


if __name__ == '__main__':
    main()
