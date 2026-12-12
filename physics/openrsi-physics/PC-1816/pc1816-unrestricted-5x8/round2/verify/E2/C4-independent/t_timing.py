import time, numpy as np, wlib, random
cfg = wlib.Config([0, 1, 10, 11, 12, 13, 16])
g0 = wlib.h2x(np.eye(3)/3)
t=time.time(); viol, nt = cfg.check(g0, 1e-7); print('check at I/3: viol', len(viol), 'tested', nt, 'time %.2f'%(time.time()-t), 'calls', cfg.calls)
# master with random words
rng = random.Random(11)
S = set(tuple(rng.randrange(3) for _ in range(7)) for _ in range(10))
dirs = wlib.gellmann16()
for (k, s, d) in dirs[:4]:
    for rnd in range(30):
        t=time.time(); val, g, st = cfg.master(sorted(S), d); tm=time.time()-t
        t=time.time(); viol, nt = cfg.check(g, 1e-7); tc=time.time()-t
        print(k, s, rnd, '%.8f'%val, st, len(S), 'viol', len(viol), 'tested', nt, 'tm %.2f tc %.2f'%(tm, tc))
        if not viol: break
        for dd, w in viol[:60]: S.add(w)
