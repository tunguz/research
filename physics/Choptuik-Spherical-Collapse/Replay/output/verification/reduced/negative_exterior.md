# The negative exterior and a one-step bound at the axis

[Checker](negative_exterior.py) · [Record](negative_exterior.json) ·
[Tests](../../../tests/test_reduced_negative_exterior.py)

Consider the fixed complete outgoing data, with \(R(0)=1\), compact
\(h=(r\psi)_r\), and central proper time \(U=2t\). The inputs below
imply that the full cone evolves regularly with \(1-2m/r>0\) through
the weak cut and for all subsequent times. Writing \(t_w\) for that
cut, \(a=1+t-t_w\) thereafter, the estimates are
\[
 \begin{split}
 |h_r|&\le C(a+r)^{-3},\qquad |\psi_r|\le C/[a(a+r)^2],\\
 |g-1|+|b-1|&\le C a^{-4},\qquad |g_t|+|b_t|\le C a^{-5},\\
 |\psi|&\le C a^{-2},\qquad 0\le M_B(t)\le C a^{-3}.
 \end{split}
\]
Here \(b=\bar g\), \(g\) is normalized at the axis, and the scalar
shift is fixed on the original cone. The constants can depend on the
member of the family. Both lapse functions and their time derivatives
are also bounded on the whole preceding slab. These are the inputs
for the separate causal completeness argument.

The comparison adapts the [moving-edge argument](../../../plan/centre_cone/bondi_stage4_exterior_bernstein.md)
and [dispersion criterion](../../../plan/centre_cone/bondi_stage4_critical_dispersion.md).
We give the details because a small bound on an inner cone alone
allows arbitrary incoming radiation outside it. The argument below
keeps the original exterior at every step. It uses a new one-step
barrier for the physical derivative at the axis.

## 1. Inputs and the common generator

Use the regular spherical [evolution and continuation criterion](continuum_proof.md#3-a-regular-evolution-with-fixed-labels).
Set
\[
 w=h_r,\qquad Q=rw,\qquad q=h-\psi=r\psi_r,\quad
 k=g/b-1,\qquad d=b/g=1-2m/r,\qquad D=\partial_t-b\partial_r.
\]
On the incoming generator \(R'=-b(t,R)\) write
\((n,k_b,W)=(q,k,Q)(t,R)\). The finite-slab inputs are as follows.

* On the original cone set \(x=\log(r/R)\), \(f=e^{-5x/2}\).
  Require \(|(Q-fW)/(1-f)|\le .02\) on \(x\ge0\), including its
  one-sided limit. This is the initial taper estimate of
  [the compact family](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch).
* Use the regular inner solution on \(0\le r\le R(t)\) through some
  \(t_w<\infty,\ R(t_w)>0\), with the same original data on
  \(0\le r\le1\). The [family transport](negative_family.py) and
  [reflected transport](negative_core_flow.py) supply enclosures
  of \((n,k_b,W)\) along this same generator and of
  \(\max_{[0,R]} |Q|\) on the terminal interval. A change in physical
  radius units leaves all three quantities unchanged. The half-period
  scalar reflections negate \(n,W\) together. Additive constants
  cancel from both.

The checker uses the [prior packet](negative_family.gz) for the 516
prior cells, repeated as often as needed. This includes zero amplitude
for use at the critical parameter. For each of the 14 reflected groups
use 240 prefix cells and eight suffixes. Each suffix has \(4N\) cells
with \(N=320,275,230\) on the first three, next two and last nine
groups, respectively. These 126 blocks are blocks 1 through 126 of
the [edge archive](../../../plan/centre_cone/results/bondi_stage4_exterior_edges.json.gz),
joined by individual hashes of all seven binary64 entries per row to
the transport. The old prior block is discarded. Interpreting the
stored numbers as their exact binary rationals, multiply by \(10^7\),
take integer floors and ceilings, then add 100 units on each side.
This covers even an extra \(10^{-5}\) in each coordinate. Intersect
with \(k_b\ge0\). Every closed strip meeting that enlarged interval
must pass, even if it meets only at an endpoint.

The following requirements are in thousandths. There is also the
global bound \(|n|\le .340\). The last two columns give the actual
bounds after enlargement in units \(10^{-7}\).

| \(k_b\) | required min \(\lvert n\rvert\) | required max \(\lvert W\rvert\) | min \(\lvert n\rvert\) | max \(\lvert W\rvert\) |
|---|---:|---:|---:|---:|
| 0–470 | 0 | 202 | 0 | 1995870 |
| 470–490 | 124 | 178 | 1254271 | 1768879 |
| 490–500 | 150 | 169 | 1510680 | 1676891 |
| 500–510 | 165 | 162 | 1660783 | 1613717 |
| 510–520 | 180 | 155 | 1809927 | 1537531 |
| 520–525 | 197 | 144 | 1982130 | 1433835 |
| 525–530 | 208 | 137 | 2089437 | 1365533 |
| 530–536 | 221 | 128 | 2214952 | 1274134 |

The 118,436 cells have \(|n|\le .3390464\) and \(k_b\le .5353866\).
The last row of **each** of the 112 suffixes gives
\(\max_{0\le r\le R(t_w)} |Q(t_w,r)|\le .1087528<.109\).
These are intervals enclosing continuous fields on the full slabs.
The arithmetic here checks the implications of the supplied intervals.
Their validity as enclosures of the physical evolution is checked
in the upstream transports.

## 2. Exact contact calculation

The radial equations and scalar evolution are
\[
 \begin{split}
 &rg_r=2gq^2,\quad (rb)_r=g,\quad rb_r=bk,\quad
 rq_r=Q-q,\quad rk_r=(1+k)(2q^2-k),\\
 &Dh=b_rq,\qquad \frac r b DQ=F(k,Q,q),\qquad
 F(k,Q,q)=(2k-1)Q+2(1+k)q^3-3kq.
 \end{split}
\]
Indeed \(D w=b_rw+b_{rr}q+b_r q_r\) and \(rb_{rr}=g_r-2b_r\).
In particular \(g\ge b\ge1\).
On a compact truncation by an outer incoming ray use the moving \(x,f\)
of §1. Suppose that \(|A|=|(Q-fW)/(1-f)|\) first reaches \(M=.35\).
The quotient is differentiable at \(x=0\) by the common simple
factor \(x\) in its numerator and denominator. It takes value
\(W+2Q_x/5\) there. Scalar reflection allows us to take \(A=M\).

Set \(z=e^{-x/4}\), \(E=z^4\), so \(f=z^{10}\). Integrating
\(q_x=Q-q\) with \(Q=fW+(1-f)A\) gives
\[
 q=En+B W+(1-E-B)p,\qquad B=2(E-f)/3,\qquad |p|\le M .
\]
The last coefficient is the integral of \(e^{y-x}(1-e^{-5y/2})\)
over \(0\le y\le x\), and \(p\) the average with that weight.
The formula is convex, so \(|q|\le M\) and \(2q^2<1/4\).

Define \(\chi=Rb(t,r)/(rb(t,R))\), \(\mathcal D=R D/b(t,R)\).
The radial equations \(d_x=1-(1+2q^2)d\) and
\(\chi_x=(1+k_b)E\,g(t,r)/g(t,R)-2\chi\) enclose \(k,\chi\)
by the constant sources \(c=0,1/4\) for \(2q^2\). In fact \(d\)
decreases with the source by scalar comparison, while \(g(t,r)/g(t,R)\)
and hence \(\chi\) increase. Writing \(i=4c\), the exact endpoints are
\[
 D_i=1+k_b+(c-k_b)z^{4+i},\qquad
 K_i=(1+c)(1+k_b)/D_i-1,\qquad
 X_i=z^{4-i}D_i/(1+c).
\]
All \(D_i\ge1\). In particular \(0\le k\le .536\) by the radial
equation, since \(2q^2<1/4\).

We have \(\mathcal DQ=\chi F(k,Q,q)\),
\(\mathcal DW=F(k_b,W,n)\) and
\(\mathcal D f=-\tfrac52 f(1-\chi)\). With
\(Z=fW+(1-f)M\), set
\[
 H(K,X)=X F(K,Z,q)-f\{F(k_b,W,n)+\tfrac52(1-X)(M-W)\}.
\]
This is separately affine in \(K,X\). It suffices to bound all
four rectangle corners. For \(i,j=0,1\) the checker forms
\[
 P_{ij}=\frac{D_i H(K_i,X_j)}{(1-z)z^{4-j}}
\]
by exact polynomial division, multiplying back to check both
endpoint cancellations. It proves \(P_{ij}<-1/1000\) even on
the closed boxes. Indeed split \(z\) in halves, \(p\in[-M,M]\)
in quarters and use both signs of \(n\) in each strip, retaining
the full allowed interval for \(W\). In each variable \(X\) of
degree \(\ell\) on \([u/1000,v/1000]\), substitute
\(X=(u+vY)/(1000(1+Y))\) and multiply by
\([1000(1+Y)]^\ell\). The monomial \(X^j\) contributes
\((u+vY)^j[1000(1+Y)]^{\ell-j}\). The code builds these univariate
columns by integer polynomial multiplication and applies one
integer matrix per axis to the cleared coefficients of
\(P_{ij}+1/1000\). All 3,391,488 coefficients in all 512 boxes
are strictly negative. The constant and leading coefficients also
give strict inequalities on the faces \(Y=0,\infty\), including
intersections of faces by taking the appropriate rows in each axis.

For \(x>0\) one has
\[
 \mathcal D A=\frac{H(k,\chi)}{1-f}+
 \left(\chi(2k-1)-\frac{5f(1-\chi)}{2(1-f)}\right)(A-M).
\]
At contact the first term is strictly negative at every finite
\(x>0\). As \(x\downarrow0\), the bracket stays bounded by the
speed endpoints. The first term has upper limit at most
\(-1/12500\), using \(D_i(1)\le5/4\) and
\((1-z)/(1-f)\to1/10\). Thus even a contact at the edge has
strictly negative derivative. Every point of the truncation,
including either moving endpoint, has an incoming past in it.
A first upper contact would have nonnegative derivative. This
proves \(|Q|\le .202f+.35(1-f)\le .35\) throughout the exterior.

## 3. Continuation through the weak cut

It suffices to work initially on finite moving cones
\(0\le r\le L(t)\), \(L'=-b(t,L)\). The interior agrees by
uniqueness, as the radial constraints and all backward feet of its
incoming rays stay inside. On the exterior up to \(t_w\),
\(|w|\le .35/R(t_w)\), and
\[
 g(t,r)\le g(t,R)\,(r/R)^{2M^2}.
\]
The inner solution is regular on a compact region. Consequently
\(|w|\) is bounded and \(b\le g\le C(1+r)^{.245}\) everywhere
with constants independent of \(L(0)\). For fixed \(X>1\), choose
\(L(0)\) so large that the integral from \(X\) to \(L(0)\) of the
reciprocal upper speed bound exceeds \(t_w\). Then \(L>X\)
throughout. The radius clock is bounded by \(\log(L(0)/X)\) and
the wave in radius units by \(L(0)\sup |w|\). Thus the compact
continuation criterion extends the solution through \(t_w\).
Increasing the truncations and using uniqueness gives all finite
radii. No estimate at infinity was assumed to prove this.

This step also works through any finite regular critical segment
with positive terminal radius, independently of the terminal inner
bound. On the negative side the terminal estimate from §1 yields
\(\sup_{r\ge0}|Q(t_w,r)|\le .35\) on this same complete cone.

## 4. A direct bound for the physical wave

Write \(s=t-t_w\ge0\). On any regular finite truncation one has
\[
 q=\frac1r\int_0^r Q\,dx,\qquad k=\frac2{rb}\int_0^r q^2g\,dx .
\]
The second formula follows by integration by parts from \(rg_r=2gq^2\).
At a radius where \(|Q|=m_*>0\) dominates \(|Q|\) at smaller radii,
\(|q|\le m_*\) and \(k\le2m_*^2\). Provided \(m_*^2\le8/65\),
\[
 \frac r b D\log|Q|\le -1+8m_*^2.
\]
Indeed for \(Qq\ge0\) the excess over \(-1\) is at most
\(6m_*^2+4m_*^4\). For \(Qq<0\) write \(v=|q|/m_*\). Then
\[
 (2+3v)k-2(1+k)m_*^2v^3
 \le 2m_*^2(2+3v-v^3)\le8m_*^2
\]
since \(2-3v+v^3=(1-v)^2(2+v)\).

Choose \(\delta>0\) sufficiently small and set
\[
 y=\frac r{\delta+s+r},\qquad V(y)=\frac{4y}{\sqrt{1+129y^2}} .
\]
Initially \(|Q|<V(y)\) for every \(r>0\), since \(V(1)^2=8/65>.35^2\).
For precision, \(V(y)/r=4/\sqrt{(\delta+r)^2+129r^2}\) at \(s=0\).
This dominates the bounded initial \(|w|\) near zero by choosing a
small radius and then a small \(\delta\). Outside this radius use
monotonicity in \(r\) of \(V\). At a positive-radius contact
\(m_*=V(y)\), this same monotonicity makes the preceding estimate
applicable. But
\[
 \frac r b D\log V=
 \left(1-\tfrac{129}{16}V^2\right)
 \left(-1+\frac{r(b-1)}{b(\delta+s+r)}\right)
 \ge -1+\tfrac{129}{16}V^2 > -1+8m_*^2 .
\]
This contradicts first contact.

There is a subtlety at \(r=0\). Although \(Q,V\) vanish there, the
ratio need not tend to zero. To justify the last argument, work
on a fixed compact regular interval \(0\le s\le S\), and first use
\(y_\eta=(r+\eta)/(\delta+s+r+\eta)\) with \(\eta>0\).
The factor \(r/b\) in the derivative gives the lower bound
\[
 \frac r b D\log y_\eta
 =-\frac{r}{r+\eta}+
   \frac{r(b-1)}{b(\delta+s+r+\eta)}\ \ge -1 .
\]
All contact estimates therefore hold unchanged, and \(Q/V(y_\eta)\)
is continuous and zero at the axis. Pass to \(\eta\downarrow0\)
after excluding contact. Continuity of \(w\) at zero now gives
\[
 |w|\le\frac4{\sqrt{(\delta+s+r)^2+129r^2}}\le\frac4{\delta+s+r}
\]
including at the axis. This avoids iterating a fractional power bound
to control the physical derivative. Integrating \(2q^2/r\) with this
estimate on \(r\le\delta\) and \(|q|^2\le8/65\) afterwards gives
\(g\le C(1+r/\delta)^{16/65}\). The same compact continuation
argument as §3 applies on every finite time interval. In particular
\(d\ge 1/(1+16/65)>0\) throughout this future.

**Range of the argument.** More generally, if a regular complete cut
with the spatial falloff of §5 satisfies
\(\sup|Q|\le M<1/\sqrt8\), choose \(A>0,\ B>8\) with
\(M^2<1/(A+B)\). Use \(V(y)=y/\sqrt{A+B y^2}\).
The logarithmic slope is \(1-BV^2\) and \(V(1)^2<1/8\).
The same contact proof works since \(6+4V^2<8\), with initial
strictness at small radii by choosing \(\delta\) sufficiently small.
It gives \(|w|\le A^{-1/2}/(\delta+s+r)\). Thus the one-step
axis argument has no dependence on the special initial profile
once the complete cut is small. The verified numbers here use
\(A=1/16,\ B=129/16\).

## 5. Uniform control at infinity

We have uniform boundedness of \(q,Q\) and a uniform positive lower
bound on \(d\) for the entire evolution of each fixed negative
member, using compactness of the past core. The Hawking mass obeys
\[
 m_r=dq^2,\qquad gDm=-(rD\psi)^2 .
\]
The radial identity follows from \(d=b/g\). For the other identity
use \(Dq=b_r q-D\psi\), \(D d=-2Dm/r-(1-d)b/r\) and
\([D,\partial_r]=b_r\partial_r\). Then
\((gDm)_r=-2bqD\psi\) and \((rD\psi)_r=bq/r\) by the scalar equation.
Integrate from the regular center. Every backward incoming ray reaches
the original cone by continuation on compact truncations. Thus
\(0\le m\le M_0\) for the finite original mass \(M_0\), and
\(\int_0^\infty q^2\,dr\le C M_0\). In particular \(k=O(1/r)\).
The identity \((rq^3)_r=q^2(3Q-2q)\) gives \(|q|^3\le C/r\).

Along an incoming characteristic, parameterized by radius \(x\)
increasing into the past, one has
\[
 \left|\frac{dw}{dx}\right|\le
 \frac{2k|Q|+2(1+k)|q|^3+3k|q|}{x^2}.
\]
For \(x\ge1\) this is \(O(x^{-3})\). Integration from the original
cone with compact \(w\) therefore yields \(w=O(r^{-2})\).
The integral for \(q\) improves this to \(q=O(\log(2r)/r)\).
Reinsert these two bounds to get \(dw/dx=O(\log(2x)/x^4)\),
so \(w=O(\log(2r)/r^3)\). Now \(q=O(1/r)\), and one final
integration gives \(|w|\le C(1+r)^{-3}\) for all times.
The lapse is uniformly bounded by integrating \(2q^2/r\) using
\(q=O(r)\) near zero. Also \(h_t=bw+b_rq=O(r^{-3})\) at infinity,
so \(h(\infty)=0\) is preserved and \(h=O(r^{-2})\).

On each compact slab these estimates give a smooth null end by the
[compactified equations and flux calculation](causal_proof.md#3-smooth-null-infinity-on-regular-slabs).
The argument uses just the spatial tails above. It also applies to the
critical solution restricted to any finite regular segment of §3.

## 6. Time decay

Start with \(|w|\le C(1+s+r)^{-\nu}\), \(\nu=1\) by §4.
On the last half of a time interval ending at \(s\), put \(A=1+s/2\).
The spatial tail from §5 and the induction hypothesis give
\[
 |Q|\le C\min(xA^{-\nu},x^{-2})\le C\min(xA^{-\nu},A^{-2\nu/3})=:J(x).
\]
The last majorant is nondecreasing. Consequently \(|q|\le J\) and
\(k\le2J^2\). The radius at \(s/2\) of a ray ending at \(r\) is at
least \(r+s/2\), since \(b\ge1\). The initial contribution on that
ray is \(O((1+s+r)^{-3})\) by the spatial tail. Its subsequent change
in \(w\) is bounded by
\[
 C\int_0^\infty J(x)^3 x^{-2}\,dx \le C' A^{-7\nu/3}
\]
by splitting at \(A^{\nu/3}\). On \(r\le1+s\) this yields the next
exponent \(\min(3,7\nu/3)\). Outside use the spatial tail.
Two steps, \(1\to7/3\to3\), suffice.

The positive kernels now give the claimed rates. In detail,
\[
 \int_0^r\frac{x\,dx}{(a+x)^3}=\frac{r^2}{2a(a+r)^2},\qquad
 \int_0^r\frac{x^2\,dx}{(a+x)^4}=\frac{r^3}{3a(a+r)^3}.
\]
Use the first integral for \(q/r=\psi_r\), then the second for
\(m\) and \(b_r=2r^{-2}\int_0^r q^2g\,dx\). This gives
\(M_B=O(a^{-3})\) and \(b_r=O(r/[a^3(a+r)^3])\). Integrating
\(2q^2/r\) gives \(g-1=O(a^{-4})\). Both \(h,\psi\) vanish at
infinity and the derivative estimates give \(O(a^{-2})\) uniformly.
Finally \(h_t=bw+b_rq=O(a^{-3})\), hence so is its radial average
\(\psi_t\). Thus \(|q_t|\le C a^{-3}\) and
\[
 |(\log g)_t|\le4\sup_x |q_t|\int_0^\infty|\psi_r|\,dx
 \le C a^{-5}.
\]
Average \(g_t\) for the \(b_t\) estimate. On the preceding slab
the same integrals are bounded by compact regularity and the uniform
spatial tails. These calculations take limits for a fixed member
and require no common lower bound on \(R(t_w)\) as \(p\uparrow0\).

## Replay

The checker uses exact integer transforms, exact rational comparisons
and 25 symbolic identities. It consumes the prior and reflected rows.
Rebuilding the transport enclosures is a separate upstream step.

~~~sh
.venv/bin/python -B output/verification/reduced/negative_exterior.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_negative_exterior.py
~~~
