"""Experiment 2, core: two-sided shooting for regular two-axis profiles near the top of the K range.

Normalization (Lambda = -1, c = 1).  The profile lives on the fixed volume interval -1 <= x <= 1
of HIGH_ORDERS.md and BOUNDED_DEFICIT.md, with Q(+-1) = 0.  In this coordinate
    Q'' = 6G - 2,   G''' = G W,   Q W' + 3 Q' W = -10 G'',
which is the system used in ODD_PEAKS.md section 1 (P is eliminated; K is conserved).
Each half is shot from its own axis with the inward distance t = x + 1 (left) or t = 1 - x
(right), from t = 0 to the midpoint t = 1.  A regular axis germ has the data
    (g, u, a, e) = (G, G', Q', W) at the axis,
in divided variables Y = G''/e, w = W/e (w(0) = 1, Y(0) = -3a/10), so that the Kerr (affine)
germs e = 0 stay in the chart (ODD_PEAKS.md section 1).  The angular constant is
    P0 = a u + 2 g (1 - g),    K = 2 g P0 [ -3 a^3 e / 10 + 2 (1 - g)(P0 - g) ].
Unknowns of a two-axis profile: X = (gL, uL, aL, eL, gR, uR, aR, c) with eR = c eL.
Gluing at x = 0 (t = 1 on both sides): Q, G, eY equal; Q', G', eW opposite, i.e.
    QL - QR, Q'L + Q'R, GL - GR, G'L + G'R, YL - c YR, wL + c wR   all zero.
Six equations, eight unknowns: the solution set is a surface; adding K = K_target gives the fiber.
The order n is the number of sign changes of W on (-1, 1) = zeros of wL plus zeros of wR on (0, 1).

Integration: Taylor series of degree N (default 30) with the regular-singular recursion at the
axis and the ordinary recursion elsewhere, in double precision with forward-mode derivatives in
the four germ data (exact Jacobians).  Step length at most min(H, t/2, remaining) with H = 0.8/l,
reduced until the last two retained terms of every series are below TOL = 1e-16 times the sum of
the absolute terms.  (A fixed step H failed at large amplitudes: the radius of convergence
shrinks there because Q acquires complex zeros close to the real interval.)

The C++ part is embedded below and compiled once into the scratch directory given by the
environment variable EXP2_SCRATCH (default: ./exp2_scratch relative to the working directory).
This module is imported by the other exp2_*.py scripts; it does nothing when run by itself except
a quick self-test:  python3 exp2_core.py
"""
import ctypes
import hashlib
import os
import pathlib
import subprocess

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
KSTAR = 32 / 729

CPP = r"""
#include <cmath>
#include <cstring>
#include <algorithm>
#define NP 4
#define NMAX 64
static double TOL=1e-16;
extern "C" void set_tol(double t){ TOL=t; }
struct J { double v; double d[NP]; };
static inline J mk(double v){ J r; r.v=v; for(int i=0;i<NP;i++) r.d[i]=0; return r; }
static inline J var(double v,int k){ J r=mk(v); r.d[k]=1; return r; }
static inline J operator+(J a,const J&b){ a.v+=b.v; for(int i=0;i<NP;i++) a.d[i]+=b.d[i]; return a; }
static inline J operator-(J a,const J&b){ a.v-=b.v; for(int i=0;i<NP;i++) a.d[i]-=b.d[i]; return a; }
static inline J operator*(const J&a,const J&b){ J r; r.v=a.v*b.v; for(int i=0;i<NP;i++) r.d[i]=a.d[i]*b.v+a.v*b.d[i]; return r; }
static inline J operator*(double s,J a){ a.v*=s; for(int i=0;i<NP;i++) a.d[i]*=s; return a; }
static inline J operator/(const J&a,const J&b){ J r; r.v=a.v/b.v; for(int i=0;i<NP;i++) r.d[i]=(a.d[i]-r.v*b.d[i])/b.v; return r; }

struct Ser { J q[NMAX+4], g[NMAX+4], y[NMAX+3], w[NMAX+3]; };

static void axis_coeffs(J G0,J U0,J A0,J E,int N,Ser&s){
  s.q[0]=mk(0); s.q[1]=A0; s.g[0]=G0; s.g[1]=U0; s.w[0]=mk(1); s.y[0]=(-0.3)*A0;
  for(int k=0;k<=N;k++){
    s.q[k+2]=(1.0/((k+1)*(k+2)))*(6.0*s.g[k]-mk(k==0?2.0:0.0));
    s.g[k+2]=(1.0/((k+1)*(k+2)))*(E*s.y[k]);
    J acc=mk(0); for(int i=0;i<=k;i++) acc=acc+s.g[i]*s.w[k-i];
    s.y[k+1]=(1.0/(k+1))*acc;
    J r=(-10.0)*s.y[k+1];
    for(int i=2;i<=k+2;i++) r=r-((double)(k+2-i))*(s.q[i]*s.w[k+2-i]);
    for(int i=1;i<=k+1;i++) r=r-(3.0*(i+1))*(s.q[i+1]*s.w[k+1-i]);
    s.w[k+1]=r/(((double)(k+4))*A0);
  }
}
static void reg_coeffs(const J st[6],J E,int N,Ser&s){
  s.q[0]=st[0]; s.q[1]=st[1]; s.g[0]=st[2]; s.g[1]=st[3]; s.y[0]=st[4]; s.w[0]=st[5];
  for(int k=0;k<=N;k++){
    s.q[k+2]=(1.0/((k+1)*(k+2)))*(6.0*s.g[k]-mk(k==0?2.0:0.0));
    s.g[k+2]=(1.0/((k+1)*(k+2)))*(E*s.y[k]);
    J acc=mk(0); for(int i=0;i<=k;i++) acc=acc+s.g[i]*s.w[k-i];
    s.y[k+1]=(1.0/(k+1))*acc;
    J r=(-10.0)*s.y[k];
    for(int i=1;i<=k;i++) r=r-((double)(k-i+1))*(s.q[i]*s.w[k-i+1]);
    for(int i=0;i<=k;i++) r=r-(3.0*(i+1))*(s.q[i+1]*s.w[k-i]);
    s.w[k+1]=r/(((double)(k+1))*s.q[0]);
  }
}
// evaluate the six state components at offset h (jets)
static void eval_state(const Ser&s,int N,double h,J out[6]){
  J Q=mk(0),Qp=mk(0),G=mk(0),Gp=mk(0),Y=mk(0),W=mk(0);
  for(int k=N+2;k>=0;k--){ Q=h*Q+s.q[k]; G=h*G+s.g[k]; }
  for(int k=N+2;k>=1;k--){ Qp=h*Qp+((double)k)*s.q[k]; Gp=h*Gp+((double)k)*s.g[k]; }
  for(int k=N+1;k>=0;k--){ Y=h*Y+s.y[k]; W=h*W+s.w[k]; }
  out[0]=Q; out[1]=Qp; out[2]=G; out[3]=Gp; out[4]=Y; out[5]=W;
}
static void eval_vals(const Ser&s,int N,double h,double*o){
  double Q=0,Qp=0,G=0,Gp=0,Y=0,W=0;
  for(int k=N+2;k>=0;k--){ Q=h*Q+s.q[k].v; G=h*G+s.g[k].v; }
  for(int k=N+2;k>=1;k--){ Qp=h*Qp+k*s.q[k].v; Gp=h*Gp+k*s.g[k].v; }
  for(int k=N+1;k>=0;k--){ Y=h*Y+s.y[k].v; W=h*W+s.w[k].v; }
  o[0]=Q;o[1]=Qp;o[2]=G;o[3]=Gp;o[4]=Y;o[5]=W;
}
// returns 0 ok, 1 Q<=0 inside, 2 G<=0, 3 nonfinite
extern "C" int side(const double* prm,double t_end,double H,int N,int nout,const double* tout,
                    double* xout,double* endst,double* jac,int* nodes,double* wlast){
  if(N>NMAX) N=NMAX;
  Ser s; J E=var(prm[3],3);
  axis_coeffs(var(prm[0],0),var(prm[1],1),var(prm[2],2),E,N,s);
  double tc=0; int io=0; int cnt=0; double lastw=1.0; int status=0;
  J st[6];
  double hprev=H;
  while(true){
    double h=std::min(std::min(H,1.5*hprev),t_end-tc);
    if(tc>0) h=std::min(h,0.5*tc);
    // truncation control: last two terms below TOL times the absolute sum, for every series
    for(int tries=0;tries<60;tries++){
      bool good=true;
      const J* arr[4]={s.q,s.g,s.y,s.w}; int top[4]={N+2,N+2,N+1,N+1};
      for(int c=0;c<4 && good;c++){
        double sum=0,p=1; for(int k=0;k<=top[c];k++){ sum+=std::fabs(arr[c][k].v)*p; p*=h; }
        double tail=std::fabs(arr[c][top[c]].v)*std::pow(h,top[c])+std::fabs(arr[c][top[c]-1].v)*std::pow(h,top[c]-1);
        if(tail>TOL*sum) good=false;
      }
      if(good) break;
      h*=0.7;
    }
    hprev=h;
    // samples
    while(io<nout && tout[io]<=tc+h+1e-15){ double o[6]; eval_vals(s,N,tout[io]-tc,o); for(int c=0;c<6;c++) xout[6*io+c]=o[c]; io++; }
    // nodes and positivity on a sub-grid
    const int SUB=16;
    bool final_step=(tc+h>=t_end-1e-15);
    for(int j=1;j<=SUB;j++){ double o[6]; eval_vals(s,N,h*j/SUB,o);
      if(!std::isfinite(o[0])||!std::isfinite(o[5])) {status=3;}
      if(o[0]<=0 && !(j==SUB && tc+h>=t_end && false)) status=(status?status:1);
      if(o[2]<=0) status=(status?status:2);
      if(final_step && j==SUB) continue;
      if(o[5]!=0){ if((o[5]>0)!=(lastw>0)) cnt++; lastw=o[5]; } }
    eval_state(s,N,h,st);
    tc+=h;
    if(status) break;
    if(tc>=t_end-1e-15) break;
    reg_coeffs(st,E,N,s);
  }
  for(int c=0;c<6;c++){ endst[c]=st[c].v; for(int k=0;k<NP;k++) jac[c*NP+k]=st[c].d[k]; }
  *nodes=cnt; *wlast=lastw;
  return status;
}
"""


def _scratch():
    d = pathlib.Path(os.environ.get('EXP2_SCRATCH', 'exp2_scratch')).resolve()
    d.mkdir(parents=True, exist_ok=True)
    return d


_lib = None


def lib():
    global _lib
    if _lib is None:
        tag = hashlib.sha1(CPP.encode()).hexdigest()[:10]
        so = _scratch() / f'exp2_shoot_{tag}.so'
        if not so.exists():
            src = _scratch() / f'exp2_shoot_{tag}.cpp'
            src.write_text(CPP)
            tmp = so.with_suffix(f'.{os.getpid()}.tmp')
            subprocess.run(['clang++', '-O3', '-std=c++17', '-fPIC', '-shared', str(src), '-o', str(tmp)],
                           check=True)
            os.replace(tmp, so)
        L = ctypes.CDLL(str(so))
        dp = ctypes.POINTER(ctypes.c_double)
        L.side.argtypes = [dp, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp,
                           ctypes.POINTER(ctypes.c_int), dp]
        L.side.restype = ctypes.c_int
        L.set_tol.argtypes = [ctypes.c_double]
        L.set_tol.restype = None
        _lib = L
    return _lib


def _ptr(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def side(prm, H, N=30, t_end=1.0, tout=None):
    """Shoot one half.  Returns (status, end state (6), Jacobian 6x4, (nodes, w just before t_end),
    samples nout x 6).  Sign changes of w are counted on a 16-point sub-grid of every Taylor step,
    excluding the last sub-point of the last step."""
    L = lib()
    p = np.ascontiguousarray(prm, dtype=float)
    if tout is None:
        tout = np.zeros(0)
    tout = np.ascontiguousarray(tout, dtype=float)
    xo = np.zeros((len(tout), 6))
    end = np.zeros(6)
    jac = np.zeros((6, 4))
    nodes = ctypes.c_int(0)
    wl = np.zeros(1)
    st = L.side(_ptr(p), float(t_end), float(H), int(N), len(tout), _ptr(tout), _ptr(xo), _ptr(end), _ptr(jac),
                ctypes.byref(nodes), _ptr(wl))
    return st, end, jac, (nodes.value, wl[0]), xo


# ----------------------------------------------------------------------------- order data
def kfun(m):
    return 8 * m**3 * (1 - m)**2 * (1 - 2 * m)


def order_data(n):
    l = n + 3
    b = 10 / (3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    return dict(n=n, l=l, b=b, m=m, Kn=kfun(m), alpha=2 * (1 - m), beta=2 * (1 - 2 * m))


def upper_root(K):
    from scipy.optimize import brentq
    return brentq(lambda m: kfun(m) - K, 1 / 3, 0.5, xtol=1e-17, rtol=1e-15)


def depth(n, K):
    """eps_n = exp(-(n+1) pi gamma/omega) at the upper homogeneous root of K."""
    m = upper_root(K)
    g = np.sqrt(3 * m - 1)
    w = 0.5 * np.sqrt(25 - 35 * m)
    return float(np.exp(-(n + 1) * np.pi * g / w))


def tau_of_K(n, K):
    b = order_data(n)['b']
    return float(np.log(KSTAR / K) / b**2)


def K_of_tau(n, tau):
    b = order_data(n)['b']
    return float(KSTAR * np.exp(-b * b * tau))


# ----------------------------------------------------------------------------- angular constant
def kval(z):
    g, u, a, e = z
    P0 = a * u + 2 * g * (1 - g)
    return 2 * g * P0 * (-0.3 * a**3 * e + 2 * (1 - g) * (P0 - g))


def kgrad(z):
    g, u, a, e = z
    P0 = a * u + 2 * g * (1 - g)
    S = -0.3 * a**3 * e + 2 * (1 - g) * (P0 - g)
    dP = np.array([2 - 4 * g, a, u, 0.0])
    dS = np.array([-2 * (P0 - g) + 2 * (1 - g) * (dP[0] - 1), 2 * (1 - g) * dP[1],
                   -0.9 * a * a * e + 2 * (1 - g) * dP[2], -0.3 * a**3])
    base = np.array([2 * P0 * S, 0, 0, 0]) + 2 * g * dP * S + 2 * g * P0 * dS
    return base


# ----------------------------------------------------------------------------- the glued system
class Glue:
    """Residuals and exact Jacobian of the gluing equations for a given order."""

    def __init__(self, n, N=30, Hfac=0.8):
        self.n = n
        self.od = order_data(n)
        self.H = Hfac / self.od['l']
        self.N = N
        self.calls = 0

    def halves(self, X):
        gL, uL, aL, eL, gR, uR, aR, c = X
        eR = c * eL
        sl, EL, JL, nl, _ = side([gL, uL, aL, eL], self.H, self.N)
        sr, ER, JR, nr, _ = side([gR, uR, aR, eR], self.H, self.N)
        self.calls += 2
        return (sl, EL, JL, nl), (sr, ER, JR, nr)

    def order(self, X):
        """Interior sign changes of W: both halves plus a possible change across x = 0."""
        (sl, EL, JL, nl), (sr, ER, JR, nr) = self.halves(X)
        c = X[7]
        jump = int(np.sign(nl[1]) != np.sign(-c * nr[1]))
        return nl[0] + nr[0] + jump

    def residual(self, X, want_jac=True):
        gL, uL, aL, eL, gR, uR, aR, c = X
        (sl, EL, JL, nl), (sr, ER, JR, nr) = self.halves(X)
        ok = (sl == 0 and sr == 0)
        sg = np.array([1, -1, 1, -1, 1, 1.0])  # sign with which the right half enters (before c)
        r = np.array([EL[0] - ER[0], EL[1] + ER[1], EL[2] - ER[2], EL[3] + ER[3],
                      EL[4] - c * ER[4], EL[5] + c * ER[5]])
        if not want_jac:
            return r, ok
        D = np.zeros((6, 8))
        D[:, 0:4] = JL
        cR = np.array([-1, 1, -1, 1, -c, c])   # coefficient of the right state in each residual
        D[:, 4:7] = cR[:, None] * JR[:, 0:3]
        # eR = c eL
        D[:, 3] += cR * JR[:, 3] * c
        D[:, 7] = cR * JR[:, 3] * eL
        D[4, 7] += -ER[4]
        D[5, 7] += ER[5]
        return r, ok, D

    def scales(self, X):
        """Residual scales for convergence tests."""
        b = self.od['b']
        return np.array([b, b, 1.0, b, b, 1.0])


def xscale(od):
    """Scales of the eight unknowns (for the arclength metric)."""
    b, l, m = od['b'], od['l'], od['m']
    from math import factorial, sqrt
    E = m * b * sqrt(2 * l + 1) * factorial(l + 3) / (48 * factorial(l - 3))
    return np.array([b, b * l**2 / 4, b, E, b, b * l**2 / 4, b, 1.0])


def seed(n):
    """Homogeneous Kerr resonance of order n in divided variables: eL = 0, c = (-1)^l."""
    od = order_data(n)
    b, m, l = od['b'], od['m'], od['l']
    return np.array([m, 0.0, 2 * b, 0.0, m, 0.0, 2 * b, (-1.0)**l])


if __name__ == '__main__':
    # self-test: the saved odd peak centre of ODD_PEAKS.md for n = 5 must glue symmetrically
    cen = (PROJECT / 'odd_peak_centres.txt').read_text().split('\n')
    for line in cen[:4]:
        f = line.split()
        if not f:
            continue
        n = int(f[0])
        z = [float(v) for v in f[1:5]]
        gl = Glue(n)
        st, E, Jm, nodes, _ = side(z, gl.H, gl.N)
        print(n, 'K =', repr(kval(z)), ' E=(Qp,Gp,w) at midpoint:', E[1], E[3], E[5], ' nodes(half) =', nodes)
