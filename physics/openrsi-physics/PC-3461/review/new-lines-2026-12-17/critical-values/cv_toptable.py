"""Table of the tangency points at the tops for the three phases (from cv_tops.py output).  FLOATING POINT.
Run: python cv_toptable.py DATA > tops_table.txt"""
import pathlib, sys
import numpy as np
D = pathlib.Path(sys.argv[1])
R = list(np.load(D/'tops.npy', allow_pickle=True)) + list(np.load(D/'tops2.npy', allow_pickle=True))
print('# Tangency points of the order-n surface at its top, for the three phases. FLOATING POINT.')
print('# n | top (K_n even, M_n odd) | max |K*-top|/top | max |min Theta-(n+1)| | spread of A* (max dist between phases) | |A*-c(K*)| |'
      ' dTheta/dK th50/th60/it | eigenvalues of C = H/(dTheta/dK) (it) | max rel. spread of C between phases | |grad_A Theta| at A* (max)')
for n in sorted(set(r['n'] for r in R)):
    rs = [r for r in R if r['n'] == n]
    A = np.array([r['A'] for r in rs]); spread = max(np.linalg.norm(a - b) for a in A for b in A)
    C = [r['C'] for r in rs]; cs = max(np.linalg.norm(a - b) for a in C for b in C)/np.linalg.norm(C[0])
    ev = np.linalg.eigvalsh([r for r in rs if r['phase'] == 'it'][0]['C'])
    dk = {r['phase']: r['dTdK'] for r in rs}
    gmax = max(np.linalg.norm(r['g_0.0005']) for r in rs)
    print('%2d | %.13f | %.1e | %.1e | %.1e | %.3e | %.4g / %.4g / %.4g | %.4f, %.4f | %.1e | %.1e' % (
        n, rs[0]['Ktop'], max(abs(r['rel']) for r in rs), max(abs(r['T'] - n - 1) for r in rs), spread, rs[0]['dc'],
        dk['th50'], dk['th60'], dk['it'], ev[0], ev[1], cs, gmax))
