"""Floating-point probes of the fixed-axis fold and ridge tests. See experiment.md."""

import argparse
import math
from collections import defaultdict
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE = Path(__file__).resolve().parent
G = [
    0.001,
    0.01,
    0.03,
    0.05,
    0.08,
    *[i / 40 for i in range(4, 17)],
    1 / 3,
    0.45,
    0.5,
    0.6,
    0.7,
    0.8,
    0.9,
]
Y = [0.03, 0.07, *[i / 40 for i in range(4, 35)], 1 / 3, 2 / 3, 0.9, 0.95]
ORDERS = (*range(13), 14, 16)

# Just change the nodal cap and driver in a temporary translation unit.
DRIVER = r"""
int main(int argc,char**argv){
    int jobs=atoi(argv[1]),replay=atoi(argv[2]);
    vector<Probe> input;double g,q;int n;
    while(cin>>g>>q>>n)input.emplace_back(n,g,q);
    atomic<int> next(0);vector<thread> workers;
    for(int i=0;i<jobs;i++)workers.emplace_back([&]{
        for(;;){
            int j=next++;
            if(j>=int(input.size()))break;
            auto& p=input[j];
            double h=bound(p.g,p.q);
            if(!(rank_at(p.g,p.q,h*1e-12)==0&&rank_at(p.g,p.q,h)>p.n))continue;
            for(int a=0;a<2&&!p.valid;a++){
             if(replay)p.solve<28>(0,h,true,12,a);else p.solve<26>(0,h,true,10,a);
            }
        }
    });
    for(auto& w:workers)w.join();
    cout<<setprecision(17);
    for(auto& x:input)x.emit(cout);
}
"""


def build(exe):
    ray = (HERE.parent / "rays.cpp").read_text().split("int main(")[0]
    ode = (HERE.parents[1] / "census.cpp").read_text()
    assert ray.count('#include "../census.cpp"') == ode.count("int cap=6;") == 1
    source = ray.replace(
        '#include "../census.cpp"', ode.replace("int cap=6;", "int cap=18;")
    )
    subprocess.run(
        [
            "clang++",
            "-std=c++17",
            "-O3",
            "-ffp-contract=off",
            "-x",
            "c++",
            "-",
            "-o",
            exe,
        ],
        input=source + DRIVER,
        text=True,
        check=True,
    )


def test(exe, jobs, replay):
    errors = [0.0, 0.0, 0.0]

    def batch(vals):
        raw = "".join(f"{g} {q} {n}\n" for n, g, q in vals)
        lines = subprocess.check_output(
            [exe, str(jobs), str(int(replay))], input=raw, text=True
        ).splitlines()
        assert len(lines) == len(vals)
        for key, row in zip(vals, lines):
            n, g, q, w, lo, K, phase, kerr, mid, dg, dq, dw, ok = map(
                float, row.split(",")
            )
            assert (
                (n, g, q) == key
                and ok
                and dw != 0
                and all(map(math.isfinite, (w, K, dg, dq, dw, phase, kerr, mid)))
            ), row
            for i, num in enumerate((phase, kerr, mid)):
                errors[i] = max(errors[i], abs(num))
            u = (1 - g) * (1 - 2 * g * dg / (w * dw))
            v = 1 - 2 * q - 2 * q * (1 - q) * dq / (w * dw)
            trans = (
                w * dw / (w * abs(dw) + g * (1 - g) * abs(dg) + q * (1 - q) * abs(dq))
            )
            yield (g, u, v, trans, K)

    shots = [(n, g, q) for n in ORDERS for q in sorted(Y) for g in sorted(G)]
    mesh = list(batch(shots))
    curves = defaultdict(list)
    for (n, g, q), r in zip(shots, mesh):
        curves[n, q].append(r)
    # First bracket each observed ridge in g, then solve for u=0 at fixed q.
    pending = {}
    found = {}
    for key, curve in curves.items():
        brackets = [(a, b) for a, b in zip(curve, curve[1:]) if a[1] * b[1] <= 0]
        assert len(brackets) == 1 and brackets[0][0][1] > 0
        pending[key] = brackets[0]
    for i in range(16):
        if not pending:
            break
        todo = []
        for (n, q), (a, b) in pending.items():
            z = (a[0] * b[1] - b[0] * a[1]) / (b[1] - a[1])
            todo.append((n, z, q))
        for (n, g, q), r in zip(todo, batch(todo)):
            a, b = pending[n, q]
            if abs(r[1]) < 1e-9:
                found[n, q] = r
                del pending[n, q]
            else:
                pending[n, q] = (a, r) if r[1] < 0 else (r, b)
    assert not pending

    def pairs(n):
        row = [found[n, q] for q in sorted(Y)]
        assert row[0][2] > 0 > row[-1][2]
        return zip(row, row[1:])

    diff = min(a[2] - b[2] for n in ORDERS for a, b in pairs(n))
    assert all(a < bound for a, bound in zip(errors, (1e-10, 1e-10, 1e-6)))
    print("cut", 12 if replay else 10, "mesh", len(mesh), "orders", *ORDERS)
    print(
        "min normalized radial derivative %.8g, min 1-|v| %.8g"
        % (min(r[3] for r in mesh), min(1 - abs(r[2]) for r in mesh))
    )
    print(
        "u=0 interpolated points", len(found), "min adjacent decrease in v %.8g" % diff
    )
    print(
        "max abs phase, relative K, midpoint residuals %.3g %.3g %.3g" % tuple(errors),
        flush=True,
    )
    return mesh + [found[k] for k in sorted(found)]


def edges(exe, jobs):
    """Stress test near the faces. Flag every rejected row, including solver failures."""
    gs = (
        1e-5,
        0.0005,
        0.001,
        0.008,
        0.04,
        0.115,
        0.21,
        0.31,
        1 / 3,
        0.38,
        0.58,
        0.75,
        0.875,
        0.94,
        0.99,
        0.999,
    )
    qs = (1e-6, 0.0001, 0.001, 0.01, 0.33, 0.67, 0.99, 0.999, 0.9999, 1 - 1e-6)
    vals = [(n, g, q) for n in range(17) for g in gs for q in qs]
    raw = "".join(f"{g} {q} {n}\n" for n, g, q in vals)
    lines = subprocess.check_output(
        [exe, str(jobs), "1"], input=raw, text=True
    ).splitlines()
    assert len(lines) == len(vals)
    accepted = []
    failed = residual = 0
    for key, row in zip(vals, lines):
        n, g, q, w, lo, K, phase, kerr, mid, dg, dq, dw, ok = map(float, row.split(","))
        assert key == (n, g, q)
        if not ok:
            failed += 1
            continue
        if not (abs(phase) < 1e-10 and abs(kerr) < 1e-10 and abs(mid) < 1e-6):
            residual += 1
            continue
        v = 1 - 2 * q - 2 * q * (1 - q) * dq / (w * dw)
        radial = w * dw / (w * abs(dw) + g * (1 - g) * abs(dg) + q * (1 - q) * abs(dq))
        accepted.append((radial, 1 - abs(v)))
    print(
        "edge mesh",
        len(vals),
        "accepted",
        len(accepted),
        "failed",
        failed,
        "residual rejected",
        residual,
    )
    print(
        "min normalized radial derivative %.8g, min 1-|v| %.8g"
        % (min(a for a, b in accepted), min(b for a, b in accepted))
    )
    assert all(a > 0 and b > 0 for a, b in accepted)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, default=8, choices=range(1, 33), metavar="N"
    )
    parser.add_argument("--edges", action="store_true", help="run the stress mesh only")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "probe"
        build(exe)
        if args.edges:
            edges(exe, args.jobs)
            raise SystemExit(0)
        first, second = (test(exe, args.jobs, replay) for replay in (False, True))
        print(
            "max differences in g, u, v, radial derivative, K",
            *(
                "%.3g" % max(abs(a[j] - b[j]) for a, b in zip(first, second))
                for j in range(5)
            ),
        )
