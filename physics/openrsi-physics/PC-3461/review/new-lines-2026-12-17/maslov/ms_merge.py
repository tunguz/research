"""Independent check of the rotation index without the reversal: merge the 360-ray crossings with the dense
hairpin sector (600 rays on +-0.16 rad around the double end A_dbl) and take the turning number of the plain
polygon (log kappa, U_L) in ray order. FLOATING POINT.

Run:  python ms_merge.py DATA_DIR SECTOR_DIR
"""
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_frames import rotation  # noqa: E402


def main():
    d, s = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    print('# K n | sector rays with one crossing | min log kappa (full / sector) | rot of merged polygon (max turn) '
          '| expected (+1 even, 0 odd) | verdict')
    for fs in sorted(s.glob('ms_K*_n*.npz'), key=lambda p: (float(p.stem.split('_')[1][1:]), int(p.stem.split('_')[2][1:]))):
        fd = d/fs.name
        if not fd.exists():
            continue
        zs, zd = dict(np.load(fs)), dict(np.load(fd))
        n = int(zs['n']); K = float(zs['K'])
        ths, thd = zs['th'], zd['th']
        lo, hi = ths.min(), ths.max()
        keep = (thd < lo) | (thd > hi)
        th = np.concatenate([thd[keep], ths])
        lk = np.concatenate([zd['out'][keep, 16], zs['out'][:, 16]])
        A = np.concatenate([zd['A'][keep], zs['A']])
        o = np.argsort(th)
        UL = 2*A[o, 0] + A[o, 1]
        r, mt = rotation(lk[o], UL)
        full = len(ths) == int(zs['nrays'])
        # the hairpin tip carries the minimum of log kappa, which must equal minus the maximum (reversal)
        tipgap = abs(lk.min() + lk.max())
        res = tipgap < 0.02 and full
        exp = 1 if n % 2 == 0 else 0
        print('K=%-8g n=%2d | %3d/%3d | %7.2f / %7.2f, max %6.2f, tip gap %.1e | %+.2f (%.2f) | %+d | %s'
              % (K, n, len(ths), int(zs['nrays']), zd['out'][:, 16].min(), zs['out'][:, 16].min(), lk.max(), tipgap,
                 r, mt, exp, ('resolved, ' + ('agrees' if abs(r - exp) < 1e-6 else 'DISAGREES')) if res
                 else 'tip not resolved'))


if __name__ == '__main__':
    main()
