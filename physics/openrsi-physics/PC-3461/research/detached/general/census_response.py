"""Test the integral response rule on solutions found with K fixed.

Use stored upper and lower words without finding a radial crossing. The
tangent phase is differentiated at a different section from the census.
Results are floating-point diagnostics only.
"""

import csv
import gzip
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from experiment import HERE

DRIVER = r"""
struct Sample { double g,k,hi,lo; Tangent value; };
int main(int argc,char** argv) {
    vector<Sample> samples;
    Sample s;
    while(cin>>s.g>>s.k>>s.hi>>s.lo) samples.push_back(s);
    atomic<int> next(0);
    vector<thread> jobs;
    for(int i=0;i<atoi(argv[1]);i++) jobs.emplace_back([&] {
        for(;;) {
            int j=next++;
            if(j>=int(samples.size())) return;
            auto& row=samples[j];
            DD g(row.g),p(row.hi,row.lo),D=DD(row.k)/(2*g*p);
            row.value=terminal<28>(row.g,D/(D+p),D+p,12);
        }
    });
    for(auto& worker:jobs) worker.join();
    cout<<setprecision(17);
    for(auto& row:samples) {
        auto& y=row.value;
        cout<<y.v.a<<' '<<y.t[0].a<<' '<<y.t[1].a<<' '<<y.t[2].a<<'\n';
    }
}
"""


def main():
    with gzip.open(HERE.parents[1] / "census_roots.csv.gz", "rt") as fp:
        rows = list(csv.DictReader(fp))
    assert all(r["polished"] == r["accepted"] == "1" for r in rows)
    data = "".join(f"{r['g']} {r['K']} {r['p']} {r['p_low']}\n" for r in rows)
    src = (HERE.parent / "rays.cpp").read_text().split("double bound(")[0]
    assert src.count("double G,double Q,DD W") == 1
    # Keep both double words of the ratio reconstructed from the stored p.
    src = src.replace("double G,double Q,DD W", "double G,DD Q,DD W")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "derivative"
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
        out = subprocess.check_output(
            [exe, str(min(os.cpu_count() or 1, 12))], input=data, text=True
        )
    phi, dg, dq, dw = np.loadtxt(out.splitlines()).T
    assert len(phi) == len(rows)
    g, p, K, n = (
        np.array([float(r[key]) for r in rows]) for key in ("g", "p", "K", "n")
    )
    w = p + K / (2 * g * p)
    q = 1 - p / w
    # Split the radial derivative into the two logarithmic jet partials.
    xp = (1 - q) * w * dw - q * (1 - q) * dq
    xd = q * w * dw + q * (1 - q) * dq
    v = (xp - xd) / (xp + xd)
    print("fixed K census", len(rows), "max residual", abs(phi).max())
    for i in range(6):
        sel = n == i
        print(
            i,
            sel.sum(),
            "min 1-|v|",
            min(1 - abs(v[sel])),
            "min normalized radial derivative",
            min(
                (
                    w
                    * dw
                    / (w * abs(dw) + g * (1 - g) * abs(dg) + q * (1 - q) * abs(dq))
                )[sel]
            ),
        )
    assert abs(phi).max() < 1e-8 and (xp > 0).all() and (xd > 0).all()


if __name__ == "__main__":
    main()
