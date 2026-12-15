"""Independent nonlinear tests against the certified interface slopes."""
from pathlib import Path
import sys
import csv

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from audit import Projection,details
import shoot


def run():
    # Values rounded from response_bound.py, in the same volume label.
    targets={3:-.085076217540226, 6:-.094754591998683, 7.2:-.095115173730048}
    rows=[]
    for tau in (-.6,-.1,.1,.6):
        shoot.CASES[tau]=(f"n1_{tau}","profiles.json")
    for D,expected in targets.items():
        for n,m in ((22,6),(32,8),(44,10)):
            f={}
            for tau in (-.6,-.1,.1,.6):
                p=Projection(tau,n,m,D,ref_power=3)
                data=p.balance()
                d=details(p,data)
                assert d["metric"]<1.e-6 and abs(d["dJ"])<1.e-7
                assert d['trace_P4']*tau<0
                print(D,n,tau,"c4 %.11g  Einstein %.4g"%(d['trace_P4'],d['ein']),flush=True)
                rows.append(dict(depth=D,radial=n,angular=m,tau=tau,**d))
                f[tau]=d["trace_P4"]
            s1=(f[.1]-f[-.1])/.2
            s6=(f[.6]-f[-.6])/1.2
            ext=(36*s1-s6)/35
            print("Central",s1,"extrapolated",ext,"error",ext-expected,flush=True)
            if n==44:
                assert abs(ext-expected)<1.e-5
    with (HERE/"calibration.csv").open("w",newline="") as stream:
        w=csv.DictWriter(stream,fieldnames=rows[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()
