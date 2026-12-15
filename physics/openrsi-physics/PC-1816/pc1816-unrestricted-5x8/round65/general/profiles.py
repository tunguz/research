from itertools import combinations, product, chain

if not __debug__:
    raise RuntimeError("enable assertions")


def groups(a):
    return [tuple(range(sum(a[:i]), sum(a[: i + 1]))) for i in range(len(a))]


def flat(a):
    return tuple(chain.from_iterable(a))


class Formula:
    def __init__(self, a, b, hit_cap):
        self.cl = []
        self.n = 0
        X, Y = groups(a), groups(b)
        self.M = [[self.new() for j in flat(Y)] for i in flat(X)]
        for r, s in combinations(self.M, 2):
            for j, k in combinations(flat(Y), 2):
                self.add(-r[j], -r[k], -s[j], -s[k])
        for M, W, Z in ((self.M, X, Y), (list(zip(*self.M)), Y, X)):
            for r in M:
                for z in Z:
                    for x in combinations(z, min(len(z), hit_cap + 1)):
                        self.add(*[-r[j] for j in x])
            for w in W:
                for i, j in zip(w, w[1:]):
                    self.lex(M[i], M[j])
            for w, u in zip(W, W[1:]):
                if len(w) == len(u):

                    def label(x):
                        return (
                            flat(M[i] for i in x)
                            if M is self.M
                            else [M[i][j] for j in flat(Z) for i in x]
                        )

                    self.lex(label(w), label(u))
            for ww in product(*W):
                flags = [self.new() for z in Z]
                self.add(*flags)
                for z, f in zip(Z, flags):
                    for j in z:
                        self.add(-f, *[M[i][j] for i in ww])

    def add(self, *l):
        self.cl.append(l)

    def lex(self, a, b):
        old = self.new()
        self.add(old)
        for x, y in zip(a, b):
            same = self.new()
            self.add(-old, -x, y)
            self.add(-old, x, y, same)
            self.add(-old, -x, -y, same)
            old = same

    def new(self):
        self.n += 1
        return self.n

    def show(self):
        print(self.n, len(self.cl))
        for c in self.cl:
            print(*c, 0)


if __name__ == "__main__":
    # Test all total deficits through two, then the larger lists 244/555
    # and 333/555. Smaller equal-length inputs are ordered first.
    for a, b in [
        ("244", "444"),
        ("334", "444"),
        ("344", "344"),
        ("344", "444"),
        ("444", "444"),
        ("244", "555"),
        ("333", "555"),
    ]:
        Formula(tuple(map(int, a)), tuple(map(int, b)), 5).show()
    # Two hits per row or column on the lists after restriction.
    for a, b in [
        ("234", "444"),
        ("244", "344"),
        ("333", "444"),
        ("334", "344"),
        ("224", "444"),
        ("233", "444"),
        ("244", "244"),
    ]:
        Formula(tuple(map(int, a)), tuple(map(int, b)), 2).show()
