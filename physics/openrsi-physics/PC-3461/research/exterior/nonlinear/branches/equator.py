"""Tune the wall depth to match the equatorial Hopf derivative, then test the rest."""
import numpy as np
from audit import Projection, details, cut
from trace_branches import output
import hunt
from experiment import refine
from deeper import extend


def equator(p, data):
    u = np.array([0.])
    gi, _, ki, _ = cut(*p.inside(u))
    go, _, ko, _ = cut(*p.outside(data[0], p.z[:1], u), u, u)
    return (ko[0,1,1]/go[0,1,1] - ki[0,1,1]/gi[0,1,1])


def tune(p, data):
    # The sign change on +4 occurs on the high-clock side of the fold.
    # On -6 the earlier secant continuation already nearly matched at D=9.
    prior = None
    for i in range(12):
        depth = p.depth
        e = equator(p, data)
        print(p.tau, p.n, 'D %.11g  eq %.4g' % (depth, e), flush=True)
        if abs(e) < 5.e-10:
            return p, data
        if prior is None:
            step = .01 if p.n == 22 else .0005
            guess = data
        else:
            old, d, f = prior
            step = -e*(depth-d)/(e-f)
            step = np.clip(step, -.035, .035)
            guess = tuple(cur+step*(cur-prev)/(depth-d) for cur,prev in zip(data,old))
        prior = data, depth, e
        p = Projection(p.tau, p.n, p.m, depth+step, ref_power=3)
        data = p.balance(guess)
    raise ArithmeticError("equator secant")


def run(tau):
    if tau == 4:
        p = Projection(tau, 22, 6, 6.75, ref_power=3)
        data = p.balance(hunt.load(tau)[2])
    else:
        for q, data in extend(tau):
            pass
        p = Projection(tau, 22, 6, q.depth, ref_power=3)
        data = p.balance(data)
    rows = []
    for n,m in ((22,6),(32,8),(44,10),(52,12)):
        if n != 22:
            q, data = refine(p, data, n, m, power=3)
            p = Projection(tau, n, m, q.depth, ref_power=3)
            data = p.balance(data)
        p, data = tune(p, data)
        obs = details(p, data)
        b4, rms = hunt.projection(p, data[0], 48)
        err = max(abs(hunt.residual(p, hunt.pack(p, data))))
        rows.append(dict(tau=tau,radial=n,angular=m,depth=p.depth,collocation=err,
                         circle=equator(p, data),b4=b4,**obs))
        print('c4 %.7g  jump %.7g  Einstein %.4g' %
              (obs['trace_P4'],obs['jump'],obs['ein']), flush=True)
        assert err < 2.e-7 and abs(obs['dJ']) < 1.e-8
    assert abs(rows[-1]['equator']) < 1.e-8 and rows[-1]['metric'] < 1.e-8
    assert rows[-1]['ein'] < .001 and abs(rows[-1]['jump']) > .1
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    output('equator.csv', run(4) + run(-6))
