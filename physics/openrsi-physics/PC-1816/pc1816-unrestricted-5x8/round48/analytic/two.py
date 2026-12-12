"""Two repeated rays, no high degrees. Exact union bounds only."""
from itertools import combinations_with_replacement

from verify import Report, many_neighbours, peak


def one_active(n, m, r, d):
    # Choose x everywhere on X. The other repeated ray, if on X, may
    # hit at most one slot in each of up to two Y inputs many times.
    u = n-r
    groups = [(2, 1)] + [(2, 2)]*(d-1) + [(3, 2)]*(m-d)
    regular = sum(peak(t, u, cap=c) for t, c in groups)
    delta = [peak(t, u, cap=c, high=True)-peak(t, u, cap=c) for t, c in groups]
    # With both repeats on X, one can also fix the common axes and
    # choose Y uniformly. Then controls have no repeated directions.
    other = (r-1)*peak(2, m-1)+u*peak(3, m-1)
    return regular, min(regular+sum(sorted(delta, reverse=True)[:2]), other)


def same_side(n, m, h, k, overlap):
    # h inputs contain a repeated ray. k chosen matches account for
    # both repeats. overlap denotes the one possible unmatched double.
    u = n-h
    groups = [(2, 1)]*k + [(3, 2)]*(m-k)
    # The two further deletions may fall on the same ordinary target.
    # Trim voluntarily up to two even when fewer slots must be dropped.
    a = max(sum(peak(t-removed.count(i), u, cap=c)
                for i, (t, c) in enumerate(groups))
            for removed in combinations_with_replacement(range(m), 2)
            if all(removed.count(i) < t for i, (t, c) in enumerate(groups)))
    # Alternatively fix all matches, then choose Y uniformly.
    b = (h-k-overlap)*peak(2, m-k) + overlap*peak(1, m-k) + u*peak(3, m-k)
    return min(a, b)


def fix_repeats(u, v, separate):
    # After x and y have been chosen everywhere, each side has at
    # most one regular binary and, if separate, one cap-one binary.
    binary = min(u, 1+separate)
    groups = ([(2, 2)]+[(2, 1)]*separate+[(3, 2)]*v)[:v]
    return sum(peak(t, u-binary, binary, c) for t, c in groups)


def fix_matches(n, m, r, s, separate, perpendicular):
    # One common match, or two distinct matches for the two repeats.
    # In the perpendicular case the two binary families do not interact.
    u = n-r-separate
    v = m-s-separate
    return ((s-1)*peak(2, u, 0 if perpendicular else r-1)
            + v*peak(3, u, r-1))


def main():
    report = Report()
    for n in range(3, 15):
        for m in range(3, 1+44//n):
            for h in range(3, n+1):
                for k, overlap in ((1, 0), (2, 0), (2, 1)):
                    case = n, m, h, k, overlap
                    report.add("same side, both active", same_side(*case), case)
            for r in range(2, n+1):
                for d in (1, 2):
                    case = n, m, r, d
                    regular, both = one_active(*case)
                    report.add("same side, one active", both, case)
                    report.add("opposite, one active, nonorthogonal", regular, case)
                report.add("opposite, one active, perpendicular",
                           many_neighbours(n, m, r, 3), (n, m, r))
                for s in range(2, m+1):
                    for separate in (0, 1):
                        if min(n-r, m-s) < separate:
                            continue
                        for perp in range(separate+1):
                            case = n, m, r, s, separate, perp
                            bounds = [fix_matches(*case),
                                      fix_matches(m, n, s, r, separate, perp)]
                            if not perp:
                                bounds += [fix_repeats(n-r, m-s, separate),
                                           fix_repeats(m-s, n-r, separate)]
                            tag = ("shared match", "separate", "perpendicular")[separate+perp]
                            report.add("opposite, both active, "+tag, min(bounds), case)
    report.finish()


if __name__ == "__main__":
    main()
