"""Summary of the certified sample (output of up_sample.py) restricted to the upper parts.

For each order n: the levels of Experiment 2 inside the upper part (depth eps_n(K) >= 1e-2, from the
peak down), the number of sampled points certified there, the number with a certified zero count equal
to n + 1 (order exactly n), the deepest level at which every sampled point (except mesh-planning
failures) passed, and the range of certified K enclosures.

Usage: UP_SCRATCH=SCRATCH python3 -B up_summary.py > up_sample_summary.txt
"""
import csv
import math
import os
import pathlib

KSTAR = 32 / 729


def kfun(m):
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def upper_root(K):
    lo, hi = 1 / 3, 0.5  # kfun decreases on (1/3, 1/2) from K_* to 0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if kfun(mid) > K:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def depth(n, K):
    m = upper_root(K)
    return math.exp(-(n + 1) * math.pi * math.sqrt(3 * m - 1) / (0.5 * math.sqrt(25 - 35 * m)))


def main():
    scr = pathlib.Path(os.environ["UP_SCRATCH"])
    print("Certified sample of the upper parts (eps_n >= 1e-2).  Every 'certified' row is a CERTIFIED")
    print("existence and local-uniqueness statement for a tile of relative half-width 1e-6 around a")
    print("sampled point of an Experiment 2 fiber; 'order n' means the certified zero count of Y is n+1.")
    print()
    print("n   levels  points  certified  order=n  plan-fail  K range of certified enclosures      levels with a certified point")
    for n in range(4, 13):
        f = scr / f"sample_n{n:02d}.csv"
        if not f.exists():
            continue
        l = n + 3
        b = 10 / (3 * l * (l + 1) - 8)
        rows = list(csv.DictReader(open(f)))
        inside = [r for r in rows if depth(n, KSTAR * math.exp(-b * b * float(r["tau"]))) >= 1e-2 * (1 - 1e-9)]
        taus = sorted(set(float(r["tau"]) for r in inside))
        cert = [r for r in inside if r["ok"] == "1"]
        okn = [r for r in cert if r["order"] == str(n)]
        plan = [r for r in inside if r["why"] == "plan"]
        klo = min(float(r["Klo"]) for r in cert)
        khi = max(float(r["Khi"]) for r in cert)
        deepest = sum(1 for t in taus if any(float(r["tau"]) == t for r in cert))
        print(f"{n:<3} {len(taus):>5}  {len(inside):>6}  {len(cert):>9}  {len(okn):>7}  {len(plan):>9}  "
              f"[{klo:.10f}, {khi:.10f}]  {deepest} of {len(taus)}")
    print()
    print("Failure reasons other than mesh planning are 'not inside' (Krawczyk inclusion failed at this tile")
    print("size); all but one of them are the exact Kerr vertex points (eL = 0, chart (uL, c)).  Mesh-planning")
    print("failures occur on the deepest, most asymmetric profiles.  Zero-count failures (certified but order")
    print("not decided) are tiles where a zero of Y could not be separated from a step end at bisection depth 22.")


if __name__ == "__main__":
    main()
