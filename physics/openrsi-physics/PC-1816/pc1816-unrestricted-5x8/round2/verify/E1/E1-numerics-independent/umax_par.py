"""Parallel version of umax.py (same method), split over LCM root branches j (closed sets whose
first ppc-extension item is j).  Positive control (support-144 maximal sets) is counted but only
tested by the oracle in the serial run (logs/umax_serial_partial.log).
Usage: umax_par.py nproc time_limit_s"""
import json, sys, time, os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

def branch(j):
    import e1lib as L
    NG, NL, HIT = L.NG, L.NL, L.HIT
    ALLW = (1 << L.NW) - 1
    NOTHIT = [ALLW & ~h for h in HIT]
    pc = int.bit_count
    def closure(T):
        E = 0
        for g in range(NG):
            if not (T & NOTHIT[g]):
                E |= 1 << g
        return E
    O = L.Oracle('SCS')
    st = dict(j=j, closed=0, maximal145=0, maximal145_feasible=0, maximal144=0, oracle=0, max_value=-9.0)
    feas = []
    t0 = time.time()
    def rec(E, T, core, sup):
        st['closed'] += 1
        max145 = sup >= 145
        max144 = True
        for g in range(NG):
            if (E >> g) & 1:
                continue
            s2 = pc(T & HIT[g])
            if s2 >= 144:
                max144 = False
                if s2 >= 145:
                    max145 = False
                    break
        if max145:
            st['maximal145'] += 1
            st['oracle'] += 1
            if (E >> NL) == 0:
                v = L.lp_value(E)
            else:
                v, _ = O.value(E)
            st['max_value'] = max(st['max_value'], v)
            if v > -1e-7:
                st['maximal145_feasible'] += 1
                feas.append((hex(E), sup, v))
        elif max144 and sup == 144:
            st['maximal144'] += 1
        for k in range(core + 1, NG):
            if (E >> k) & 1:
                continue
            T2 = T & HIT[k]
            s2 = pc(T2)
            if s2 < 144:
                continue
            E2 = closure(T2)
            low = (1 << k) - 1
            if (E2 & low) != (E & low):
                continue
            rec(E2, T2, k, s2)
    E0 = closure(ALLW)
    if not (E0 >> j) & 1:
        T2 = ALLW & HIT[j]
        s2 = pc(T2)
        if s2 >= 144:
            E2 = closure(T2)
            low = (1 << j) - 1
            if (E2 & low) == (E0 & low):
                rec(E2, T2, j, s2)
    st['time_s'] = round(time.time() - t0, 1)
    st['feasible'] = feas[:10]
    return st

if __name__ == '__main__':
    import multiprocessing as mp
    nproc = int(sys.argv[1]); TL = float(sys.argv[2])
    import e1lib as L
    t0 = time.time()
    out = {'branches': {}, 'complete': False}
    with mp.get_context('spawn').Pool(nproc) as pool:
        it = pool.imap_unordered(branch, list(range(L.NG)), chunksize=1)
        done = 0
        try:
            while True:
                st = it.next(timeout=max(1.0, TL - (time.time() - t0)))
                out['branches'][st['j']] = st
                done += 1
                tot = {k: sum(b[k] for b in out['branches'].values()) for k in ('closed', 'maximal145', 'maximal145_feasible', 'maximal144', 'oracle')}
                mv = max(b['max_value'] for b in out['branches'].values())
                print('branch', st['j'], 'done (%d/%d)' % (done, L.NG), json.dumps(tot), 'max_value %.3e' % mv, '%.0fs' % (time.time() - t0), flush=True)
                out['totals'] = tot; out['max_value_over_maximal145'] = mv
                json.dump(out, open('umax_par.json', 'w'), indent=1)
        except StopIteration:
            out['complete'] = True
        except mp.TimeoutError:
            print('TIME LIMIT: incomplete; branches done', sorted(out['branches']), flush=True)
            pool.terminate()
    out['time_s'] = round(time.time() - t0, 1)
    json.dump(out, open('umax_par.json', 'w'), indent=1)
    print('FINAL complete=%s' % out['complete'], json.dumps(out.get('totals')), flush=True)
