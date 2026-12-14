"""Test the geometric trace jumps on each additional fixed-depth root."""
from audit import Projection,details,save
from audit_cut import warm
from hunt import DEPTH,load


def run():
    rows=[]
    for tau,depth in DEPTH.items():
        for i,state in enumerate(load(tau)):
            p=Projection(tau,22,6,depth,ref_power=3)
            for n,m in ((32,8),(44,10)):
                q=Projection(tau,n,m,depth,ref_power=3)
                state=warm(p,q,state)
                p=q
                r=details(q,state)
                _,slope=q.tangent(state)
                print(tau,i,n,'trace4 %.8g trace_eq %.8g jump %.6g rms %.6g tangent %.6g gauss %.3g'%(
                    r['trace_P4'],r['trace_eq'],r['jump'],r['rms'],slope['fixed_spin'],r['gauss_outer']),flush=True)
                assert r['gauss_inner']<1.e-7
                if n==44:
                    assert r['gauss_outer']<.001
                    assert r['ein']<.001
                    assert abs(r['trace_P4']-rows[-1]['trace_P4'])<1.e-4
                rows.append(dict(tau=tau,depth=depth,root=i,n=n,m=m,**r,
                                 unconstrained=slope['unconstrained'],fixed_spin=slope['fixed_spin']))
    save('audit_roots.csv',rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
