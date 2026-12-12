"""Exact counting for the repeated-axis argument. No numerical optimizers."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import subprocess
import sys


@lru_cache(None)
def peak(t, u, b=0, cap=2, high=False):
    """t slots, <=u ternary and <=b binary controls. Only slot zero may be high."""
    options = []
    for i in range(t):
        limit = u+b if high and i == 0 else cap
        options.append([(o, j, 1-F(2, 3)**o*F(1, 2)**j)
                        for o in range(min(limit, u)+1)
                        for j in range(min(limit-o, b)+1)])
    return max(prod(x[2] for x in a) for a in product(*options)
               if sum(x[0] for x in a) <= u and sum(x[1] for x in a) <= b)


class Report:
    def __init__(self):
        self.bounds = {}

    def add(self, name, prob, case):
        if not 0 <= prob < 1:
            raise ValueError((name, prob, case))
        self.bounds.setdefault(name, []).append(prob)

    def finish(self):
        for name, values in sorted(self.bounds.items()):
            print(f"{name}: {len(values)} tests, largest {max(values)}")


def shared_x(n, m, r):
    # Y also has x. Private choices leave <=r binary X inputs. An
    # identical pair removes one such input and the short Y target.
    u = n-r
    a = (m-1)*peak(3, u, min(3, r)) + F(1, 9)
    b = F(r, 9) + min(2, u)*peak(3, m-1, 1) + max(0, u-2)*peak(3, m-1)
    # Or choose x at every input containing it, on both sides.
    c = (m-1)*peak(3, 0, u)
    return min(a, b, c)


def many_neighbours(n, m, r, d):
    # At least one x-basis matched. Private controls cannot touch
    # any Y input with a neighbour of x.
    if n <= 4:
        return F(6*(n-1), 3*8)
    u, b = n-r, min(3, r-1)
    return (m-d)*peak(3, u, b) + (d-1)*peak(3, u)


def ordinary_case(n, m, r, d):
    # At least one x-basis matched. Select x, leaving a marked pair.
    # Include every location of a possible large-degree target.
    u = n-r
    groups = [(2, 1)] + [(2, 2)]*(d-1) + [(3, 2)]*(m-d)
    base = sum(peak(t, u, cap=c) for t, c in groups)
    worst = base + max(peak(t, u, cap=c, high=True)-peak(t, u, cap=c)
                       for t, c in groups)
    if worst < 1:
        return base, worst
    # For the only difficult tuples, the large-degree answer must
    # survive. The marked match is therefore safe to select instead.
    if not (base < 1 and (n, m, r, d) == (8, 5, 2, 2)):
        raise ValueError(("unexpected fallback", n, m, r, d))
    return base, (m-2)*peak(3, u, r-1) + peak(3, u, r-1, high=True)


def exceptional_pair(n, m, r, d, marked, kind):
    # A non-x block shares its high-degree axis. Remove both copies
    # of that axis and select x. kind=2 means z survives as an
    # alternative before the x choice. kind=1 means z was the axis.
    u = n-r-1
    groups = ([(2, 1)]*marked + [(2, 2)]*(d-marked-int(kind != 0))
              + [(3, 2)]*(m-d-int(kind == 0)))
    if len(groups) != m-1:
        raise ValueError("incorrect target count")
    base = peak(1 if kind == 2 else 2, u, cap=1)
    base += sum(peak(t, u, cap=c) for t, c in groups)
    extra = sorted((peak(t, u, 1, c)-peak(t, u, cap=c)
                    for t, c in groups), reverse=True)
    bound = base + sum(extra[:2])
    if bound < 1:
        return "paired", bound
    if not (marked == 0 and kind == 2 and d == 2 and n >= 7):
        raise ValueError(("unexpected pair fallback", n, m, r, d, marked, kind))
    # No x-basis match. Select the remaining Y singleton alone,
    # restore x as an option, and allow a second binary X input.
    a = F(1, 9) + peak(2, m-1) + (n-2)*peak(3, m-1)
    return "paired fallback", a


def one_match(n, m):
    # A high companion on X. Fix the other companion, then try
    # either direction of random choices on the residual inputs.
    a = F(1, 9) + peak(2, n-1) + (m-2)*peak(3, n-1)
    b = max(i*peak(3, m-2, 2)+j*peak(3, m-2, 1)+(n-1-i-j)*peak(3, m-2)
            for i, j in product(range(3), range(7))
            if i+j <= n-1 and 2*i+j <= 6)
    return min(a, b)


def two_high(n, m):
    # No repetitions. Two exceptional disjoint matches. X is smaller.
    u = n-2
    return max(i*peak(2, u, 1, 1) + (2-i)*peak(2, u, 0, 1)
               + j*peak(3, u, 2) + k*peak(3, u, 1) + (m-2-j-k)*peak(3, u)
               for i, j, k in product(range(3), range(3), range(5))
               if i+2*j+k <= 4 and j+k <= m-2)


def main():
    report = Report()
    for n in range(3, 15):
        for m in range(3, 1+44//n):
            if n <= m:
                report.add("two high, disjoint", two_high(n, m), (n, m))
            report.add("two high, one match", one_match(n, m), (n, m))
            report.add("two high, overlapping", F(2, 9)+(m-2)*peak(3, n-1), (n, m))
            for r in range(2, n+1):
                case = n, m, r
                report.add("x on both sides", shared_x(*case), case)
                for d in range(3, m+1):
                    report.add("d >= 3", many_neighbours(*case, d), case+(d,))
                for d in (1, 2):
                    data = case+(d,)
                    base, high = ordinary_case(*data)
                    report.add("marked regular", base, data)
                    report.add("marked with possible high slot", high, data)
                    if r == n:
                        continue
                    for marked, kind in product((0, 1), range(3)):
                        if marked+int(kind != 0) > d or (not marked and not kind):
                            continue
                        tag, val = exceptional_pair(*data, marked, kind)
                        report.add(tag, val, data+(marked, kind))
    report.finish()


if __name__ == "__main__":
    if "--local" not in sys.argv:
        prior = Path(__file__).resolve().parents[2]/"round47"/"geometry"/"verify.py"
        subprocess.run([sys.executable, "-B", str(prior)], check=True)
    main()
