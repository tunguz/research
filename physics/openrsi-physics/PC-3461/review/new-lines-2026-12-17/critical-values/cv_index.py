"""Index (winding number) of the finite-difference gradient around every cell of a zoom grid.  FLOATING POINT.
Run: python cv_index.py ZOOM.npz"""
import sys
import numpy as np


def cell_index(F, x, y):
    Fx = np.gradient(F, x, axis=0); Fy = np.gradient(F, y, axis=1)
    th = np.arctan2(Fy, Fx)
    def d(a, b):
        return (b - a + np.pi) % (2*np.pi) - np.pi
    c00, c10, c11, c01 = th[:-1, :-1], th[1:, :-1], th[1:, 1:], th[:-1, 1:]
    w = d(c00, c10) + d(c10, c11) + d(c11, c01) + d(c01, c00)
    return np.rint(w/(2*np.pi)).astype(int), Fx, Fy


if __name__ == '__main__':
    d = dict(np.load(sys.argv[1], allow_pickle=True))
    F = d['F']; a = d['angs'] - d['a0']; u = d['us']
    idx, Fx, Fy = cell_index(F, a, u)
    nz = np.argwhere(idx != 0)
    print('%s: grid %dx%d, cells with nonzero gradient index: %d (sum %d)' % (sys.argv[1].split('/')[-1], F.shape[0], F.shape[1], len(nz), idx.sum()))
    for i, j in nz[:30]:
        print('   cell a=%+.3e u=%.4f index %+d  F=%.4f' % (a[i], u[j], idx[i, j], F[i, j]))
