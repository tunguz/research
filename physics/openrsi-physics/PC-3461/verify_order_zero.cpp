// PC-3461, ORDER_ZERO.md. Rigorous pointwise inequality for the n=0 bound.
// c++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off verify_order_zero.cpp -o /tmp/zero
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
    return {lo(min(min(a,b),min(c,d))), hi(max(max(a,b),max(c,d)))};
}
I operator/(I x, I y) {
    assert(y.l > 0);
    return x * I(lo(1 / y.h), hi(1 / y.l));
}
I sq(I x) {
    I y = x * x;
    return {max(0., y.l), y.h};
}

struct Exp {
    I e, m, n; // exp, mu, nu
};
Exp direct(double v) {
    assert(abs(v) <= 90);
    I h = I(v) / 1024;
    I t = I(1) / 2, n = t;
    for (int i = 1; i <= 10; ++i) {
        t = t * h / (i + 2);
        n = n + t;
    }
    n = n + I(-0x1p-66, 0x1p-66);
    I m = 1 + h * n, e = 1 + h * m;
    for (int i = 0; i < 10; ++i) {
        n = n / 2 + sq(m) / 4;
        m = m * (e + 1) / 2;
        e = sq(e);
    }
    return {e, m, n};
}
Exp series(double v) {
    static std::unordered_map<double,Exp> cache;
    auto it = cache.find(v);
    if (it != cache.end()) return it->second;
    if (cache.size() > 100000) cache.clear();
    return cache.emplace(v,direct(v)).first->second;
}
I mu(I u) { return {series(u.l).m.l, series(u.h).m.h}; }
double lowerNu(I u) { return series(u.l).n.l; }

// Coefficients in ascending powers, with denominators as in the note.
using Poly = std::array<long long,10>;
const Poly Ap = {-1260,0,-3465,0,1470,0,-273};
const Poly Bp = {-385,0,-3465,0,-1155,0,77};
const Poly p0 = {0,4844867,0,-4498676,0,-20310272,0,50906368,0,-66522624};
const Poly q0 = {-799471,0,-7345644,0,22778768,0,-40116160,0,25595776};
const Poly t0 = {0,568876,0,-4457980,0,8246928,0,-4830912,0,473088};

I poly(Poly p, I x, int order = 0) {
    int n = 9;
    while (n > order && p[n] == 0) --n;
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < n; ++j) p[j] = p[j+1] * (j+1);
        --n;
    }
    // Translate to the midpoint by repeated synthetic division.
    double m = x.mid();
    std::array<I,10> a{};
    for (int i = 0; i <= n; ++i) a[i] = p[i];
    for (int j = 0; j < n; ++j)
        for (int i = n - 1; i >= j; --i) a[i] = a[i] + m * a[i+1];
    I f = a[n], dx = x - m;
    for (int i = n - 1; i >= 0; --i) f = a[i] + dx * f;
    return f;
}
const I b = I(5) / 14, k = I(18) / 5;

// Coefficients depending only on x. G,L,J are the weights g,l,j of D.
struct Base {
    I x,d,G,L,J,ay,au,av,cu,cv,M,P,q,t;
    Base(I x) : x(x) {
        d = 1 - sq(x);
        d.l = max(d.l, 0.);
        I A = poly(Ap,x) / 625, B = poly(Bp,x) / 1250;
        G = 6 * sq(d) * d - 3 * (A+B) / 7;
        L = -11 * (A-B) / 7;
        J = -8 * B / 7;
        ay = -poly(p0,x) / 1e6 - poly(q0,x,1) / 2e6;
        au = b * poly(Ap,x,1) / 1250;
        av = b * poly(Bp,x,1) / 2500;
        cu = b * poly(Ap,x,2) / 1250;
        cv = b * poly(Bp,x,2) / 2500;
        M = -(poly(q0,x) + poly(t0,x,1)) / 1e6;
        P = -poly(p0,x,1) / 1e6;
        q = poly(q0,x) / 1e6;
        t = poly(t0,x) / 1e6;
    }
    bool ok() const { return G.l > 0 && L.l > 0.25 && J.l > 0.25 && M.l > 1./64; }
};

// Symmetric matrix on (y,u,v). Lowering the diagonal entries is safe.
struct Quad {
    I yy,uu,vv,yu,yv,uv;
    bool pos() const {
        if (yy.l <= 0 || uu.l <= 0 || vv.l <= 0) return false;
        I A = uu.l - sq(yu) / yy.l;
        I B = vv.l - sq(yv) / yy.l;
        I C = uv - yu * yv / yy.l;
        return A.l > 0 && B.l > 0 && (I(A.l)*B.l - sq(C)).l > 0;
    }
    bool bound(I y, I u, I v) const {
        if (pos()) return true;
        if (yy.l <= 0) return false;
        // Try the completed square in y, then ordinary interval evaluation.
        I a = yu*u + yv*v;
        I V = uu.l*sq(u) + vv.l*sq(v) + 2*uv*u*v;
        if ((I(V.l) - sq(a)/yy.l + yy.l*sq(y+a/yy.l)).l > 0) return true;
        if ((yy.l*sq(y) + 2*y*a + V).l > 0) return true;
        // Try expansion about the midpoint, choosing the worst off-diagonal
        // entry if the sign of the corresponding monomial is known.
        auto worst = [](I w, I i, I j) {
            if ((i*j).l >= 0) return I(w.l);
            if ((i*j).h <= 0) return I(w.h);
            return w;
        };
        double x0 = y.mid(), x1 = u.mid(), x2 = v.mid();
        I dy = y - x0, du = u - x1, dv = v - x2;
        I R = worst(yu,y,u), S = worst(yv,y,v), T = worst(uv,u,v);
        I r0 = I(yy.l)*x0 + R*x1 + S*x2;
        I r1 = I(uu.l)*x1 + R*x0 + T*x2;
        I r2 = I(vv.l)*x2 + S*x0 + T*x1;
        I d0 = yy.l*sq(dy) + uu.l*sq(du) + vv.l*sq(dv)
               + 2*(R*dy*du + S*dy*dv + T*du*dv);
        return (r0*(x0 + 2*dy) + r1*(x1 + 2*du) + r2*(x2 + 2*dv) + d0).l > 0;
    }
};

struct Profile {
    Base a;
    I zScale,Y,yrange;
    Profile(Base base, I h) : a(base) {
        // The box h=[-12,-12] represents the entire lower tail.
        if (h.h <= -12) {
            a.M = a.M - I(1)/100;
            Y = a.P + 500;
            zScale = 0;
            yrange = -a.d * I(1023./1024,1);
            return;
        }
        auto left = series(h.l), right = series(h.h);
        I r(left.e.l,right.e.h);
        I lam((right.n/sq(right.m)).l,(left.n/sq(left.m)).h);
        yrange = a.d * (r-1);
        // After minimization in z, the last square can be multiplied by
        // the lower endpoint of its nonnegative coefficient.
        zScale = (5 / (21*sq(r) + 5*sq(a.d)/a.M)).l;
        Y = a.P + 10 * (a.d/r + (2*a.d - 12*sq(a.x))*lam) / 3;
    }
    Quad Q(double m, double g, double l, double j) const {
        I au = a.au - k*a.t*m, cu = a.cu - k*a.q*m/2;
        I e = 2*a.x - a.d*a.ay/a.M;
        I f = -a.d*au/a.M, h = -a.d*a.av/a.M;
        return {Y - sq(a.ay)/a.M + zScale*sq(e),
                a.G*g + a.L*l + a.J*j - sq(au)/a.M + zScale*sq(f),
                a.L*l + 4*a.J*j - sq(a.av)/a.M + zScale*sq(h),
                cu - a.ay*au/a.M + zScale*e*f,
                a.cv - a.ay*a.av/a.M + zScale*e*h,
                2*a.J*j - a.L*l - au*a.av/a.M + zScale*f*h};
    }
    bool outside() const {
        // Bound the part without D, for all mu in [0,3].
        for (double m : {0.,3.}) {
            Quad o = Q(m,0,0,0);
            o.uu = o.uu + 500;
            o.vv = o.vv + 500;
            if (!o.pos()) return false;
        }
        return true;
    }
    bool inside(I u, I v) const {
        I m = mu(u);
        double g = lowerNu(u), l = lowerNu(v-u), j = lowerNu(-u-2*v);
        return Q(m.l,g,l,j).bound(yrange,u,v) && Q(m.h,g,l,j).bound(yrange,u,v);
    }
};

struct Box { I x,h,u,v; };
long count = 0;
void check(Box z, bool outside, int depth = 0) {
    ++count;
    auto [x,h,u,v] = z;
    static std::map<std::pair<double,double>,Base> cache;
    const Base &a = cache.try_emplace(std::make_pair(x.l,x.h),x).first->second;
    if (a.ok()) {
        Profile P(a,h);
        if (outside ? P.outside() : P.inside(u,v)) return;
    }
    if (depth >= 70 || count > 100000000) {
        std::printf("Unresolved box at depth %d after %ld visits\n", depth, count);
        std::exit(1);
    }
    // Split preference affects speed only. Both children include the split.
    double ax = 35*x.len()/max(.01,1.+.5*a.d.l-abs(x.mid()));
    double ah = h.len(), au = 2*u.len(), av = v.len();
    if (!a.ok()) ax = 1e9;
    double e = max(max(ax,ah),max(au,av));
    I Box::*coord = ax == e ? &Box::x : ah == e ? &Box::h : au == e ? &Box::u : &Box::v;
    double split = (z.*coord).mid();
    assert((z.*coord).l < split && split < (z.*coord).h);
    Box y = z;
    (z.*coord).h = (y.*coord).l = split;
    check(y,outside,depth+1);
    check(z,outside,depth+1);
}

int main() {
    assert(std::fegetround() == FE_TONEAREST);
    constexpr double H = 47./256, U = 395./256;
    assert(series(H).e.l > (I(6)/5).h);
    assert(series(U).e.l > (I(14)/3).h);
    assert(series(U).m.h < 3);
    assert(series(14).n.l > 4000);
    assert(series(12).e.l > 160000);
    for (int i = 0; i < 64; ++i) {
        I x(i/64., (i+1)/64.);
        for (I h : {I(-12), I(-12,H)}) {
            check({x,h,I(0),I(0)},true);
            check({x,h,I(-14,U),I(-16,16)},false);
        }
    }
    std::printf("Order-zero inequality proved on all boxes (%ld visits).\n", count);
}
