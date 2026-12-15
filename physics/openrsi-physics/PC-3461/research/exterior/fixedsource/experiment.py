"""Fixed-source first variations, controls, and nonlinear finite differences."""
import csv
import numpy as np
from scipy.special import eval_legendre
from wall_response import (HERE, EPS, peak, kerr_control, data, load,
                           test, leggauss, reference, throat, wall)
from drive import end, linear_guess
from stretch import remesh


def centered(p, y, d, vector, step):
    """Re-solve full nonlinear outer equations with a *fixed* conformal metric."""
    mu, wt = leggauss(2*p.m+8)
    vals = []
    lag = (p.s/(1-p.z[0]))**2
    W0 = np.sqrt((1+2*p.s)/(2*p.s))*(lag-p.s**2)/(lag+p.s**2*(1+2*p.s))
    residual = []
    for h in (step, -step):
        b0, k0, _ = throat(p, p.tau+h, mu)
        # Exact coordinate transformations leave k in its adapted frame unchanged.
        b0[:, 3] += 2*h*vector[1]
        b0[:, 7] = (1+b0[:, 7])*np.exp(h*vector[1])-1+h*vector[2]/W0
        b0[:, 8] *= np.exp(h*vector[1])
        initial = y + h*d
        initial[0][~p.active[0]] = b0[~p.active[0]]
        y1 = p.solve(initial, tol=3e-9)
        assert np.array_equal(y1[-1], y[-1])
        gap = wall(p, y1, mu)[0]-k0
        coeff = 4.5*(wt*eval_legendre(4, mu))@gap[:, 1]
        vals.append((y1, coeff))
        residual.append(peak(p.operator(p.jet(y1))[0]))
    u, v = ((a-b)/(2*step) for a,b in zip(*vals))
    return dict(step=step, hopf4_cd=v, field_error=peak(u-d), bulk_coll=max(residual))


def run():
    records = []

    def save(**row):
        print(row['case'], ' '.join(f'{k} {float(row[k]):.9g}' for k in
              ('hopf4','jump','minimum','ein','xi','drift','lin','fd','hopf4_cd','field_error')
              if k in row), flush=True)
        records.append(row)

    # Use both the fine and coarse backgrounds in the same process.
    for label in ('fine25', 'test25', 'cut25', 'fine50', 'test50', 'fine10', 'a'):
        p, y = load(HERE.parent/'finite'/(label+'.npz'))
        vals, dy, moment, frame = test(p, y)
        save(case=label, tau=p.tau, n=p.n, m=p.m, power=p.power, zc=p.z[0],
             N=p.N, **vals)
        if label.startswith("fine"):
            np.savez_compressed(HERE/(label+'_variation.npz'), dy=dy, z=p.z, u=p.u,
                                s=p.s, tau=p.tau, N=p.N, moments=moment, params=frame)
        if label == 'test25':
            for step in (.002,.001):
                records.append(dict(case=label+'_cd',tau=p.tau,
                                    **centered(p, y, dy, frame, step)))
                print(records[-1], flush=True)
    for n,m in ((20,6),(32,10)):
        p = data(0., n, m, .5, N=40)
        p.depth = -np.log(p.z[0])
        remesh(p, 2)
        p.initial[:] = 0
        p.ref = reference(p.s, p.zz, p.uu, p.jet(p.initial))
        row = dict(tau=0., n=n, m=m, power=2, zc=.5)
        save(case='Kerr_size', **row, **kerr_control(n,m,.5))
        drive = end(p.u, 1j*EPS*linear_guess(1.,4)).imag/EPS
        for case, source in [('Kerr_frozen', None), ('Kerr_driven', drive)]:
            vals, _, _, _ = test(p, p.initial, source=source)
            save(case=case, **row, N=p.N, **vals)
    keys = dict.fromkeys(k for a in records for k in a)
    with (HERE/"response.csv").open('w') as handle:
        writer = csv.DictWriter(handle, list(keys), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
