// PC-3461, ORDER_TWO.md. Run with python3 -B verify_order_two.py.
// The Python driver supplies matrix.inc in a fresh build directory.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <map>
#include <unordered_map>
#include <utility>

#ifdef __FAST_MATH__
#error Unsafe fast arithmetic
#endif
#ifdef NDEBUG
#error Assertions required
#endif
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53 && FLT_EVAL_METHOD == 0);
using std::abs;
using std::max;
using std::min;

// Expand a rounded value to an upper bound. The additive term covers
// underflow. None of the comparisons determining success need exact rounding
// of transcendental functions.
double hi(double x) {
    assert(std::isfinite(x));
    return x + abs(x) * 0x1p-48 + 0x1p-900;
}
double lo(double x) { return -hi(-x); }

struct I {
    double l, h;
    I(double x = 0) : l(x), h(x) {}
    I(double a, double b) : l(a), h(b) { assert(l <= h); }
    double len() const { return h - l; }
    double mid() const { return (l + h) / 2; }
};
I operator+(I x, I y) { return {lo(x.l + y.l), hi(x.h + y.h)}; }
I operator-(I x) { return {-x.h, -x.l}; }
I operator-(I x, I y) { return x + (-y); }
I operator*(I x, I y) {
    double a = x.l * y.l, b = x.l * y.h, c = x.h * y.l, d = x.h * y.h;
    return {lo(min(min(a, b), min(c, d))), hi(max(max(a, b), max(c, d)))};
}
I operator/(I x, I y) {
    assert(y.l > 0);
    return x * I(lo(1 / y.h), hi(1 / y.l));
}
I sq(I x) {
    I y = x * x;
    return {max(0., y.l), y.h};
}

using std::array;
using Poly = array<I, 16>;
struct Source {
    Poly g, l, j, Ap, Bp, Ta, Tb;
} source;
struct Seed {
    I H, S;
    array<I, 3> eta, tail;
    Poly coef[2][5][3][6];
} seeds[7];
#include "matrix.inc"
// Power basis translated to the midpoint by synthetic division.
I val(Poly a, I x) {
    int n = 15;
    while (n > 0 && a[n].l == 0 && a[n].h == 0)
        n--;
    if (n == 0)
        return a[0];
    double m = x.mid();
    for (int j = 0; j < n; j++)
        for (int i = n - 1; i >= j; i--)
            a[i] = a[i] + m * a[i + 1];
    I r = a[n], z = x - m;
    for (int i = n - 1; i >= 0; i--)
        r = a[i] + z * r;
    return r;
}
// Bound log(1+a) by rescaling by powers of two and summing atanh.
I log1pBound(double a) {
    assert(a > -1 && a < 3);
    static std::unordered_map<double, I> cache;
    auto it = cache.find(a);
    if (it != cache.end())
        return it->second;
    I r = 1 + I(a);
    assert(r.l > 0);
    int k = 0;
    while (r.l < .7) {
        r = r * 2;
        k--;
    }
    while (r.h > 1.5) {
        r = r / 2;
        k++;
    }
    I z = (r - 1) / (r + 1);
    auto twice = [](I t) {
        assert(t.l >= -.34375 && t.h <= .34375);
        I a = 0;
        for (int i = 20; i >= 0; i--)
            a = a * sq(t) + I(1) / (2 * i + 1);
        return 2 * t * a + I(-0x1p-63, 0x1p-63);
    };
    I l = twice(z) + k * twice(I(1) / 3);
    return cache.emplace(a, l).first->second;
}
I qfun(double a) {
    if (a == -1)
        return I(0);
    if (abs(a) > 1. / 512)
        return (1 + I(a)) * (I(a) - log1pBound(a)) / sq(I(a));
    I r = 0;
    for (int j = 5; j >= 0; --j)
        r = I(1) / (j + 2) - a * r;
    return (1 + I(a)) * (r + I(-0x1p-55, 0x1p-55));
}
// A symmetric matrix is stored by its lower triangular entries in row order.
// Lower the diagonals, eliminate the middle variable and test the determinant.
bool pos(const I *m) {
    if (m[0].l <= 0 || m[2].l <= 0 || m[5].l <= 0)
        return false;
    I a = m[0].l - sq(m[1]) / m[2].l;
    if (a.l <= 0)
        return false;
    I c = m[5].l - sq(m[4]) / m[2].l;
    if (c.l <= 0)
        return false;
    I h = m[3] - m[1] * m[4] / m[2].l;
    return (I(a.l) * c.l - sq(h)).l > 0;
}
// Enclosures for a fixed interval of X and one parameter block.
// a indexes powers of e,w,z, then the matrix entry.
struct Context {
    I x, d, g, l, j, h, Ap, Bp, Ta, Tb, L;
    bool near;
    int num;
    I a[2][5][3][6];
    const Seed &seed;
    Context(I x, int n) : x(x), near(n == 6), num(n), seed(seeds[n]) {
        d = 1 - sq(x);
        d.l = max(0., d.l);
        g = val(source.g, x);
        l = val(source.l, x);
        j = val(source.j, x);
        assert(g.l > 0 && l.l > 0 && j.l > 0);
        h = l - 2 * j;
        L = (2 / l + 1 / j) / 18;
        Ap = val(source.Ap, x);
        Bp = val(source.Bp, x);
        Ta = val(source.Ta, x);
        Tb = val(source.Tb, x);
        for (int e = 0; e < 2; e++)
            for (int w = 0; w <= 4 - 2 * e; w++)
                for (int z = 0; z <= (near ? 2 : 0); z++)
                    for (int k = 0; k < 6; k++)
                        a[e][w][z][k] = val(seed.coef[e][w][z][k], x);
        // The coefficient array C encodes C_v, affine in w and z separately.
        I C[2][2] = {{Tb * seed.S, near ? Tb : I(0)}, {Bp * seed.H, near ? Bp : I(0)}};
        for (int k = 0; k < 3; k++) {
            int i = k == 0 ? 0 : k == 1 ? 2 : 5;
            I D = seed.eta[k] * L;
            for (int w = 0; w < 2; w++)
                for (int z = 0; z <= (near ? 1 : 0); z++) {
                    if (near && w + z == 0)
                        continue;
                    a[1][w][z][i] = a[1][w][z][i] + 2 * h * C[w][z] * D;
                    for (int r = 0; r < 2; r++)
                        for (int s = 0; s <= (near ? 1 : 0); s++) {
                            if (near && r + s == 0)
                                continue;
                            I m = D * C[w][z] * C[r][s];
                            for (int e = 0; e < 2; e++)
                                a[e][w + r][z + s][i] = a[e][w + r][z + s][i] - m;
                        }
                }
        }
    }
    I H(I s) const { return near ? seed.H + s : seed.H; }
    I Z(I s) const { return near ? s : seed.S; }
    // Lower the coefficient of the endpoint term, keeping w^2 separate.
    double tail(I w, I s) const {
        I f = 2 - 2 * x * w + 2 * sq(w) / 3;
        I t = (H(s) / seed.H) * I(max(.5, f.l)) / d.h;
        return t.l;
    }
    // Lower bounds for W and the nonnegative square from minimizing in v.
    // A failed bound on a box touching e=-1 must trigger subdivision.
    std::pair<double, double> lower(I w, I s, I e) const {
        I cu = Z(s) * Ta + H(s) * Ap * w, cv = Z(s) * Tb + H(s) * Bp * w;
        I q(qfun(e.l).l, qfun(e.h).h);
        I u = g - cu;
        I X = l + j + (u - l - j) * q - L * sq(h);
        if (X.l <= 0 && e.l <= -1)
            return {-std::numeric_limits<double>::infinity(), 0};
        double W = (X.l >= 0 ? I(X.l) / (1 + I(e.h)) : I(X.l) / (1 + I(e.l))).l;
        double clip = 0;
        if (e.l > -.999) {
            I c = 2 * L * (h * e - cv * (1 + e)) + 2 * log1pBound(e.l) - I(16) / 25;
            if (c.l > 0)
                clip = (sq(I(c.l)) / (4 * L * (1 + e))).l;
        }
        return {W, clip};
    }
};
// Degree-two Bernstein controls in z on the last block.
// Elsewhere there is only a constant control.
struct Partial {
    I p[3][2][5][6];
    I s;
    I t[3];
    Partial(const Context &c, I s) : s(s) {
        for (int a = 0; a < (c.near ? 3 : 1); a++) {
            I u = (a == 0 ? I(s.l) : a == 1 ? (I(s.l) + s.h) / 2 : I(s.h));
            I u2 = I(a == 0 ? s.l : s.h) * I(a == 2 ? s.h : s.l);
            t[a] = I((c.H(u) / c.seed.H / I(c.d.h)).l);
            for (int e = 0; e <= 1; e++)
                for (int w = 0; w <= 4 - 2 * e; w++)
                    for (int i = 0; i < 6; i++) {
                        p[a][e][w][i] = c.a[e][w][0][i];
                        if (c.near)
                            p[a][e][w][i] =
                                p[a][e][w][i] + u * c.a[e][w][1][i] + u2 * c.a[e][w][2][i];
                    }
        }
    }
};
// Degree-four Bernstein controls in w. All boxes respect its sign.
struct Window {
    I a[3][5][2][6];
    I w;
    Window(const Context &c, const Partial &q, I w) : w(w) {
        assert(w.l >= 0 || w.h <= 0);
        for (int k0 = 0; k0 < (c.near ? 3 : 1); k0++) {
            I t = q.t[k0];
            assert(t.l > 0);
            for (int e = 0; e <= 1; e++)
                for (int i = 0; i < 6; i++) {
                    I f[5];
                    for (int j = 0; j < 5; j++)
                        f[j] = j <= 4 - 2 * e ? q.p[k0][e][j][i] : I(0);
                    if (e == 0 && (i == 0 || i == 2 || i == 5)) {
                        // The positive factor 2-2Xw+2w^2/3 permits lowering the
                        // coefficient and replacing X by the worse endpoint.
                        I scale = t * c.seed.tail[i == 0 ? 0 : i == 2 ? 1 : 2];
                        f[2] = f[2] + 2 * scale;
                        f[3] = f[3] - 2 * scale * (w.l >= 0 ? c.x.h : c.x.l);
                        f[4] = f[4] + 2 * scale / 3;
                    }

                    // Horner recurrence, elevating the Bernstein degree by one each step.
                    I g[5] = {f[4]};
                    for (int r = 1; r <= 4; r++)
                        for (int k = r; k >= 0; k--) {
                            I v = f[4 - r];
                            if (k < r)
                                v = v + g[k] * w.l * (r - k) / r;
                            if (k > 0)
                                v = v + g[k - 1] * w.h * k / r;
                            g[k] = v;
                        }
                    for (int j = 0; j < 5; j++)
                        a[k0][j][e][i] = g[j];
                }
        }
    }
    bool ok(const Context &c, const Partial &p, I e) const {
        auto [W, C] = c.lower(w, p.s, e);
        if (!std::isfinite(W))
            return false;
        // Degree-two Bernstein controls in e after replacing W and the square
        // by valid scalar lower bounds. Test every resulting control matrix.
        for (int j = 0; j < 3; j++) {
            I E = (j == 0 ? I(e.l) : j == 1 ? (I(e.l) + e.h) / 2 : I(e.h));
            I E2 = I(j == 0 ? e.l : e.h) * I(j == 2 ? e.h : e.l);
            I D = W * E2 + C;
            for (int q = 0; q < (c.near ? 3 : 1); q++)
                for (int k = 0; k < 5; k++) {
                    I m[6];
                    for (int i = 0; i < 6; i++)
                        m[i] = a[q][k][0][i] + E * a[q][k][1][i];
                    m[0] = m[0] + D;
                    m[2] = m[2] + D * c.seed.eta[1];
                    m[5] = m[5] + D * c.seed.eta[2];
                    if (!pos(m))
                        return false;
                }
        }
        return true;
    }
};

// The last block includes the homogeneous solution. Lift the quadratic
// form to (w*t2,z*t2,e*t2,t0,t1), with t_i the trial coefficients.
bool lift(const Context &c, const Partial &p, const Window &a, I e) {
    if (!c.near || a.w.len() > 1.8 || e.len() > .42)
        return false;
    I s = p.s, w = a.w;
    auto [vmin, clip] = c.lower(w, s, e);
    if (vmin <= 0)
        return false;
    I A[5][5]{};
    I ws[5] = {I(1), w, sq(w), w * sq(w), sq(sq(w))};
    I ss[3] = {I(1), s, sq(s)};
    for (int m = 0; m < 2; m++)
        for (int h = 0; h <= 4 - 2 * m; h++)
            for (int z = 0; z < 3; z++) {
                for (int k = 0; k < 6; k++) {
                    I t = c.a[m][h][z][k];
                    if (t.l == 0 && t.h == 0)
                        continue;
                    // Remove one factor w,z or e for each occurrence of t2.
                    int r = k == 0 ? 2 : k == 1 || k == 3 ? 1 : 0;
                    int i = k == 0 ? -1 : k <= 2 ? 3 : 4;
                    int j = r > 0 ? -1 : k == 5 ? 4 : 3;
                    int WH = h, ZH = z, EH = m;
                    for (int q = 0; q < r; q++) {
                        int id;
                        if (WH > 0) {
                            id = 0;
                            --WH;
                        } else if (ZH > 0) {
                            id = 1;
                            --ZH;
                        } else {
                            assert(EH > 0);
                            id = 2;
                            --EH;
                        }
                        if (i < 0)
                            i = id;
                        else
                            j = id;
                    }
                    t = t * ws[WH] * ss[ZH];
                    if (EH == 1)
                        t = t * e;
                    if (k == 0 && i != j)
                        t = t / 2;
                    if (i < j)
                        std::swap(i, j);
                    A[i][j] = A[i][j] + t;
                }
            }
    I tail = c.tail(w, s);
    A[0][0] = A[0][0] + tail * c.seed.tail[0];
    A[2][2] = A[2][2] + vmin;
    for (int i = 1; i <= 2; i++)
        A[i + 2][i + 2] = A[i + 2][i + 2] + (vmin * sq(e) + clip) * c.seed.eta[i] +
                          tail * c.seed.tail[i] * sq(w);
    // Interval Schur complements, from the last variable to the first.
    for (int j = 4; j >= 0; j--) {
        if (A[j][j].l <= 0)
            return false;
        for (int i = 0; i < j; i++) {
            for (int k = 0; k < i; k++)
                A[i][k] = A[i][k] - A[j][k] * A[j][i] / A[j][j];
            A[i][i] = A[i][i] - sq(A[j][i]) / A[j][j];
        }
    }
    return true;
}

long cnt = 0;
std::map<std::pair<double, double>, Context> cells;
bool check(const Context &c, const Partial &p, const Window &a, I e) {
    cnt++;
    if (a.ok(c, p, e) || lift(c, p, a, e))
        return true;
    // Width weights guide subdivision only. Both closed children are checked.
    double ew = e.len() * 7., ww = a.w.len(), sw = p.s.len() * 3.5, xx = c.x.len() * 55;
    double z = max(max(ew, ww), max(sw, xx));
    if (ew == z) {
        return check(c, p, a, I(e.l, e.mid())) && check(c, p, a, I(e.mid(), e.h));
    }
    if (ww == z) {
        I w = a.w;

        return check(c, p, Window(c, p, I(w.l, w.mid())), e) &&
               check(c, p, Window(c, p, I(w.mid(), w.h)), e);
    }
    if (sw == z) {

        I s = p.s;
        Partial l(c, I(s.l, s.mid())), r(c, I(s.mid(), s.h));
        return check(c, l, Window(c, l, a.w), e) && check(c, r, Window(c, r, a.w), e);
    }
    if (xx < 1.e-6 || cnt > 100000000) {
        printf("failed x=%.12g, w=%.12g, s=%.12g, e=%.12g\n", c.x.l, a.w.l, p.s.l, e.l);
        exit(1);
    }
    for (I x : {I(c.x.l, c.x.mid()), I(c.x.mid(), c.x.h)}) {
        Context const &child =
            cells.try_emplace(std::make_pair(x.l, x.h), x, c.num).first->second;
        Partial pp(child, p.s);
        Window aa(child, pp, a.w);
        if (!check(child, pp, aa, e))
            return false;
    }
    return true;
}
void verify(I x, int n) {
    Context c(x, n);
    I s = n == 6 ? I(-.03659, .00610) : I(0);
    Partial p(c, s);
    for (I w : {I(-7., 0.), I(0., 7.)}) {
        Window a(c, p, w);
        for (I e : {I(-1., 0.), I(0., 2.42)}) {
            if (!check(c, p, a, e))
                std::exit(1);
        }
    }
}

int main() {
    assert(std::fegetround() == FE_TONEAREST);
    assert(2.42 > (I(29) / 12).h);
    assert(-.03659 < (-I(3) / 82).l);
    assert(.00610 > (I(1) / 164).h);
    setup();
    long total = 0;
    for (int n = 0; n < 7; n++) {
        cnt = 0;
        for (int i = 0; i < 128; i++) {
            cells.clear();
            verify(I(i / 128., (i + 1) / 128.), n);
        }
        total += cnt;
        std::printf("Order-two block %d passed (%ld visits).\n", n + 1, cnt);
        std::fflush(stdout);
    }
    std::printf("All order-two inequalities proved (%ld visits).\n", total);
}
