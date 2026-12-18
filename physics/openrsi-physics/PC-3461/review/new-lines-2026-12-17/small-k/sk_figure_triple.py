"""Figure of two triple crossings (It along one ray from c(K)); reads sk_triple.py output files.
Run: python sk_figure_triple.py OUT.png file1.npz LEVEL1 file2.npz LEVEL2"""
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

out = sys.argv[1]
pairs = [(sys.argv[i], float(sys.argv[i + 1])) for i in range(2, len(sys.argv), 2)]
fig, ax = plt.subplots(1, len(pairs), figsize=(6*len(pairs), 4))
for a, (f, L) in zip(np.atleast_1d(ax), pairs):
    z = np.load(f)
    r = z['rows']
    a.plot(r[:, 0], r[:, 1], 'k-', lw=1, label='It (half-time phase)')
    a.plot(r[:, 0], r[:, 2], 'b--', lw=0.8, label='It_raw (raw angles)')
    a.axhline(L, color='r', lw=0.8, label='level %d (order %d)' % (L, L - 1))
    f_ = r[:, 1] - L
    ch = np.where(f_[1:]*f_[:-1] < 0)[0]
    for k in ch:
        u = r[k, 0] + f_[k]/(f_[k] - f_[k + 1])*(r[k + 1, 0] - r[k, 0])
        a.plot(u, L, 'ro', mfc='none')
    a.set_ylim(L - 0.02, L + 0.02)
    a.set_xlabel('u = -log10(distance to the stable curve / rho_s)')
    a.set_ylabel('phase')
    a.set_title('K=%.0e, ray from c(K) at angle %.6f:\nthe order-%d set is crossed %d times' % (float(z['K']), float(z['theta']), L - 1, len(ch)), fontsize=9)
    a.legend(fontsize=7)
fig.tight_layout(); fig.savefig(out, dpi=90)
print('wrote', out)
