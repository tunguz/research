"""Compare exact seed derivatives with two numerical tests, without interval bounds."""

import math
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from experiment import HERE
from seed import constants
from variation_numerical import compare

DRIVER = r"""
int main() {
    cout<<setprecision(17);
    for(int n=0;n<=22;n++) {
        int l=n+3, lam=l*(l+1);
        DD g=DD(lam-6)/(3*lam-8), p=2*g*(1-g), D=p*(1-2*g);
        DD w=p+D,q=D/w;
        auto y=terminal<28>(g,q,w,12);
        cout<<"normal "<<n<<" "<<y.v.a<<" "<<(g*y.t[0]).a<<" "
            <<(p*y.t[2]-q*(1-q)*y.t[1]).a<<" "<<(D*y.t[2]+q*(1-q)*y.t[1]).a<<"\n";
        if(n>5)continue;
        for(double eps:{-1.e-5,1.e-5,-1.e-6,1.e-6}) {
            DD v=q+eps,u=w-eps*y.t[1]/y.t[2];
            for(int i=0;i<6;i++) {
                auto shot=terminal<28>(g,v,u,12);
                u-=shot.v/shot.t[2];
            }
            DD P=(1-v)*u,K=2*g*P*v*u;
            auto shot=H::shoot<28>(g,P,K,true,12);
            if(!shot.good||shot.nv!=n||shot.nu!=n+1||abs(shot.phase)>1e-13){cerr<<n<<" "<<eps<<" "<<shot.good<<" "<<shot.nv<<" "<<shot.nu<<" "<<shot.phase<<" "<<shot.kerr<<endl; return 1;}
            cout<<"return "<<n<<" "<<eps<<" "<<g.a<<" "<<P.a<<" "<<shot.g2.a
                <<" "<<shot.p2.a<<" "<<K.a<<"\n";
        }
    }
}
"""


def main():
    src = (HERE.parent / "rays.cpp").read_text().split("double bound(")[0]
    src = src.replace("double G,double Q,DD W", "DD G,DD Q,DD W")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "seed"
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-I",
                HERE.parent,
                "-O3",
                "-ffp-contract=off",
                "-x",
                "c++",
                "-",
                "-o",
                exe,
            ],
            input=src + DRIVER,
            text=True,
            check=True,
        )
        out = subprocess.check_output([exe], text=True)
    err = []
    near = {1e-5: [], 1e-6: []}
    for line in out.splitlines():
        kind, n, step, *args = line.split()
        step = float(step)
        args = list(map(float, args))
        _, _, _, N, r = constants(int(n))
        if kind == "normal":
            assert abs(step) < 1e-12
            expected = np.array(N, float)
            actual = np.array(args)
            err.append(abs(actual / actual.mean() - expected / expected.mean()).max())
            continue
        g, p, gr, pr, K = args
        W = -10 / 3 * (K / (2 * gr * pr) - 2 * (1 - gr) * (pr - gr))
        match, drift, (dh, du, _, dt) = compare(*args)
        ratio = -2 * math.sqrt(3) * (2 * dt + du - dh / 2) / W
        assert match < 1e-7 and drift < 1e-6
        near[abs(step)].append(abs(ratio / float(r) - 1))
    print("Normalized derivative discrepancy at seeds 0 to 22", max(err))
    for d, vals in near.items():
        print(
            "q offset", d, "worst relative difference from limiting response", max(vals)
        )
    assert max(err) < 1.0e-10 and max(near[1.0e-6]) < 1.0e-3


if __name__ == "__main__":
    main()
