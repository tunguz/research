# Global confinement at order nine

Take the normalized negative-\(\Lambda\) profiles with ordered axes
as in [the finite phase proof, §§1–3](ODD_EXTEND.md).
Here \(n=9,\ l=12,\ \lambda=156,\ b=1/46,\ r=10^{-9}\),
\(m=(1-b)/3,\ \alpha=31/23,\ \beta=16/23,\ K_9=m^3\alpha^2\beta\).
For every regular profile of this order, including affine resonances,
\[
 K\ge K_9\exp(-b^2r)\quad\Longrightarrow\quad
 \boxed{\ \sigma<.014,\qquad \sqrt{s^2+Z^2}<.0128\ } .            \tag{1}
\]
As in the finite proof, \(e=G/m-1,\ T=\langle e\rangle_x,\ \sigma^2=T/b+r\).
The coordinates \(s,Z\) are the normalized degree 1 and 12
Legendre coefficients of \(F=\log(G/m)/b\) for \(dX/2\).
The proof does not assume that the profile lies on the known sheet.
The [arithmetic checks](nine_bound.py) are rational. This proof
remains outside Lean.

## 1. A new length row and the mean estimates

Apply the length argument in [the medium phase proof](MEDIUM_PHASE.md)
with the following additional row.

| \(n\) | \(k\) | \(\rho\) | \(g_{\max}\) | \(g_0\) | \(g_-\) | \(g_c\) | \(r_{\max}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | .0438187 | .999414 | .34141 | .3406 | .325 | .3431 | .05215 |

| \(A\) | \(\Omega\) | high shift | weight scale | last weight | \(C\) | \(H/b\) exceeds |
|---:|---:|---:|---:|---:|---:|---:|
| .57 | 1.845 | .12 | 1.1 | 30 | 5.91 | .80 |

The verifier replays the entire [band test](verify_medium_phase.py),
including the upper bound on \(G^2P\), the drift inequality and
the intercept. Thus \(K_9(1-b^2r)>.0438187\) suffices for
\[
          h=H/b>.80,\qquad G^2P<.05215,\qquad
          e^u=G^2P/(m^3\alpha)<1.116 .
\]
We use \(k\) hereafter for \(\log(K/K_9)\), and set
\(f=\log(1+e),\ v=u-3f,\ j=3f-2u+k,\ R_u(y)=\exp y-1-y,\)
\(S=3R_u(f)+2R_u(v)+R_u(j)\). The same argument as
[order eleven, §1](ELEVEN_BOUND.md#1-mean-and-length-bounds-at-this-degree)
gives
\[
 \begin{aligned}
 .86r&<\sigma^2<1/(1-b)+r<1.012^2,\qquad |T|\le b\sigma^2,\\
 |k|,\ \langle S\rangle_x&\le7.5 b^2\sigma^2,\qquad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x\le2.5 b^2\sigma^2,\\
 \langle|e|\rangle_x,\ \langle|1/(1+e)-1|\rangle_x&\le1.6 b\sigma,\quad
 (\|v\|_{2,x},\|j\|_{2,x},\|u\|_{2,x})\le(4,8.8,7.3)b\sigma .
 \end{aligned}                                                     \tag{2}
\]
Indeed \(2.4<(4b+5)/((2+b)(1+2b))<2.5\),
\(2.5/(1-b)<1.6^2\) and
\(\langle1/(1+e)\rangle_x<1.001\) still hold.
In the pointwise estimate for \(S_0\) of that proof take
\(a=1.116,\ c=1.07\). We have \(c^2>a\),
\(c(c^2-a)^2>3a^2(a-c)(c-1)^2\) and \(4c^2>3a^2\),
so \(3e^2\le c S_0\). This gives
\[
 \langle e^2\rangle_x\le e_2 b^2\sigma^2,\qquad e_2=2.675.
\]
The same flux tests apply with \(N_0=5.055>3.75\alpha\) and
\(2\beta<6-4m/\alpha\), giving
\[
 \langle N_f\rangle_x,\ \langle Q(1+e) f_x^2\rangle_x
       \le N_0 b^2\sigma^2,\qquad
 \langle|D_u|\rangle_x\le6 b^2\sigma^2.                              \tag{3}
\]
Here \((Qf_x)_x=-b\lambda f+\alpha u+N_f\),
\((Qu_x)_x=-2bu+D_u\), with the same remainders as in the finite proof.

For the second flux we can improve the absolute mean of \(u\).
Use \(u=f-v/3-2j/3+2k/3\) and
\(|y|\le\sqrt{2R_u(y)}+R_u(y)\). For the negative case the
last inequality follows by squaring \(1-\exp y\) and using
\(2R_u(y)-(1-\exp y)^2\ge0\) from differentiation. Cauchy–Schwarz
on the three square roots has squared coefficient norm
\(1/3+1/18+4/9=5/6\), hence
\[
 \langle|u|\rangle_x
 \le\sqrt{(5/3)\langle S\rangle_x}
        +\tfrac23(\langle S\rangle_x+|k|)
 \le(\sqrt{12.5}+10 b\sigma)b\sigma<3.8 b\sigma .
\]
Integrating the zero-mean derivative from the two ends gives
\[
                  \|Qu_x\|_\infty\le(7.6+6\sigma)b^2\sigma.         \tag{4}
\]

## 2. A length estimate without a positive lower bound on \(Q/(bA)\)

Use \(A=1-x^2,\ H_*=4\sqrt A/\pi-1,\ \eta=\sqrt{25}P_{12}\),
\(H_l=\langle H_*\eta\rangle_x,\ \mathcal D_x=-\partial_x(A\partial_x)\).
As in [the finite comparison](ODD_EXTEND.md#length-and-trial-spaces) set
\[
 \widetilde H=\lambda(\lambda-\mathcal D_x)^{-1}(H_*-H_l\eta)
\]
on the complement of degree \(l\).
The sum of absolute Legendre coefficient differences from \(H_*\)
satisfies \(E_h<2(4/\pi-1)\). Consequently
\(\langle\widetilde H u\rangle_x\ge0\) by the primitive estimate
and \(u_{xx}\le0\). We use the additional norms
\[
 E_1=\|\sqrt A\,\widetilde H_x\|_{2,x}<.81,\qquad
 E_2=\|\mathcal D_x\widetilde H\|_{2,x}<3.59 .
\]
For both norms the [series calculation](verify_legendre_sums.py)
omits degree 12. For \(E_2^2\), square the coefficients, multiply by
\(\mu_i^2/(2i+1)\) with \(\mu_i=i(i+1)\), and sum through 1024.
After \(N=1024\) the absolute coefficient bound \(6l^2/i^4\)
at even indices gives tail at most \(9l^4/N^4\), since
\(\mu_i^2/(2i+1)\le2i^3\).

For \(\sigma\le z\) put
\[
 x_*=\sqrt{10(1/12+1.6 b z/4)},\quad q=(1-b)(z+x_*),\qquad
 \Delta=Q-bA .
\]
The [centered Green kernel](FINITE_EVEN.md#3-relative-length-shift)
gives \(\|\Delta/A\|_\infty\le bq\sigma\) by \(|T|\le b\sigma^2\).
We also have
\[
           |A(\Delta/A)_x|\le 2\sqrt{A/3}\,\|e\|_{2,x}.           \tag{5}
\]
In fact \(\Delta_{xx}=2(1-b)e\), with both endpoint values zero.
Put \(I_-=\int_{-1}^x(1+y)e(y)\,dy,\ I_+=\int_x^1(1-y)e(y)\,dy\).
Then
\[
 \frac{\Delta}{A}=-(1-b)\left(\frac{I_-}{1+x}+\frac{I_+}{1-x}\right),
 \quad A(\Delta/A)_x=(1-b)
       \left(\frac{1-x}{1+x}I_- -\frac{1+x}{1-x}I_+\right).
\]
For the parenthesis in the second formula the kernel has squared
\(dy/2\) norm \(2[(1-x)^2(1+x)+(1+x)^2(1-x)]/3=4A/3\).
This proves (5).

After testing the first flux against \(\widetilde H\), integrate
the variable leading coefficient error by parts **a second time**.
The derivative
\[
 (\Delta\widetilde H_x)_x=-(\Delta/A)\mathcal D_x\widetilde H+
                         A(\Delta/A)_x\widetilde H_x
\]
has \(L^2_x\) norm at most \(b\sigma(q E_2+2\sqrt{e_2/3}E_1)\).
The boundary term vanishes since \(\Delta=0\) there and
\(\widetilde H_x\) extends continuously by its Legendre equation.
Using (2) and (3) gives
\[
 b\lambda\langle(H_*-H_l\eta) f\rangle_x
 \ge -b^2\sigma^2\left[(1+E_h)N_0+
               \sqrt{2.5}(q E_2+2\sqrt{e_2/3} E_1)\right].
\]
Thus the [arcsine Jensen inequality](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
using \(e=f+R_u(f)\) gives, with \(\delta=1-h\),
\[
 \begin{aligned}
 d_p&=1-2.5b-\frac{(1+E_h)N_0+
                 \sqrt{2.5}(q E_2+2\sqrt{e_2/3}E_1)}{\lambda},\\
 \delta&\ge(1-b)(d_p\sigma^2-r+H_lZ_x),\qquad
 Z_x=\langle\eta f\rangle_x/b .
 \end{aligned}                                                     \tag{6}
\]
At \(z=1.012\) we have \(q<2,\ d_p>.80\).
Since \(|Z_x|\le\sqrt{2.5}\,\sigma\), the lower bound exceeds
\(1-.80\) at \(\sigma=.54\) and increases thereafter.
This contradicts \(h>.80\). We have proved \(\sigma<.54\)
without using a uniform positive lower bound on \(Q/(bA)\).

## 3. Two further savings in the spectral comparison

We now use the [finite comparison](ODD_EXTEND.md#2-finite-comparison-with-one-projection-retained)
on 54 closed slabs \(y\le\sigma\le z\) of width .01.
For \(\sigma<.0004\) the elementary Green estimate alone gives
\(\sqrt{s^2+Z^2}<.00067\) as in
[order eleven](ELEVEN_BOUND.md#2-spectral-exclusion).
Assume \(\sigma\ge.0004\), so \(T>0\) and
\(r/\sigma<4\cdot10^{-6}\). On each slab use
\(h_0=.80,\ e_2=2.675,\ N_0=5.055\) and (6) for \(d_p\).
As there \(L=1-qz>0\), and the four passes of the gap test
apply with \(\|V\|_2\le M\sigma/k_2\) for the transformed potential.
The last diagonal uses (4) for \(J_0=7.6+6z\). Use the same
degree-512 kernel sums and \(2/h\le2.5\). Here are the other two
changes to that proof.

### Displacement of the resonant projection

Keep \(t_-,t_+,t_x,W\) as there. Before dividing by \(t\), the
[two-ended estimate](FINITE_EVEN.md#5-controlling-the-final-diagonal)
gives
\(\|t_\theta/\sqrt d\|_2\le Wt_-\sigma/\sqrt3\) in the phase
coordinate \(X\), \(d=1-X^2\).
By the first Legendre gap, since \(\langle t\rangle=1\),
\[
 \|t-1\|_2\le t_d\sigma,\qquad t_d=Wt_-/\sqrt6,\qquad
 |x(X)-X|\le\sqrt d\, t_d\sigma .
\]
For the displacement inequality integrate \(t-1\) against
\(2\mathbf1_{[-1,X]}-(1+X)\), of squared mean norm \(d\).
Along \(x_\tau=(1-\tau)X+\tau x(X)\) one has
\(dx_\tau/dX\ge t_-\) and \(1-x_\tau^2\ge t_-^2 d\).
Using \(\|\sqrt A\,\eta_x\|_{2,x}=\sqrt\lambda\), integrate the
derivative in \(\tau\) to get
\[
 \|\eta(x(X))-\eta(X)\|_2\le \sqrt\lambda\,t_d\sigma/t_-^{3/2}.
\]
Now \(Z_x=\langle t\,\eta(x(X))F\rangle\),
\(\|\eta(x(X))\|_2\le1/\sqrt{t_-}\), and
\(\|F\|_2\le\sqrt{2.5/t_-}\,\sigma\).
Consequently (6) holds with \(Z\) in place of \(Z_x\) and
\(d_0=d_p-|H_l|Z_c\) in place of \(d_p\), taking
\[
            Z_c=\frac{\sqrt{2.5}}{t_-}
                          \left(t_x+\frac{\sqrt\lambda\,t_d}{t_-}\right).
\]

### The weighted Gram matrix

In the trial space let \(G\) be the lower bound on \(E-E_n\),
\(g_i=G+E_n-E_i>0\) for \(0\le i<n\), and \(S_g=\sum_{i<n}1/g_i\).
The lower block of the potential with rows and columns divided by
\(\sqrt{g_i}\) has norm at most \(M z S_g<1\) as before.
For its coupling to the last mode write
\[
 \mathcal G_{ij}=\frac{\langle e_n^2 e_i e_j\rangle}{\sqrt{g_i g_j}},
        \quad i,j<n,\qquad
 P=\left(\sum_{i,j<n}\mathcal G_{ij}^2\right)^{1/2}.
\]
These are the Gram entries of \(e_n e_i/\sqrt{g_i}\). The map
taking \(V\) to its inner products with these functions therefore
has squared operator norm at most \(P\). The coupling vector has
squared norm at most \((M\sigma/k_2)^2P\).
The [last diagonal estimate](ODD_EXTEND.md#the-diagonal) now gives
\[
 E-E_n\le\langle e_n^2V\rangle+
            \frac{(M\sigma/k_2)^2P}{1-M z S_g}.
\]
Indeed complete the square in the lower coordinates with diagonal
loss at least \(1-Mz S_g\) after gap scaling. This applies even
when \(E-E_n\) is negative. In the expression for \(J_*\) the
last term becomes \(h_+(M/k_2)^2 P/(1-M z S_g)\).

The [fourth-moment sums](verify_quartic.py) include each sorted
quadruple with all its permutation multiplicities. For
\(i\le j<n\) the tuple \((i,j,n,n)\) has multiplicity six if
\(i=j\) and twelve otherwise. Dividing these terms by six and
by \(g_i g_j\) gives the required sum for \(P^2\), counting
off-diagonal entries twice. The earlier exclusion test on the
full trial space still uses the unmodified fourth-moment sums.

## 4. Finishing the confinement

These replacements preserve (5) of the finite extension,
\[
         \mathcal A\sigma^2\le C_{12}Z+(1+b_m/E_n)r ,
\]
by the same two flux tests and exact linear cancellation.
After discarding by the diagonal, each remaining slab has
\(z\le.04,\ t_->.96\). Use the
[slab-dependent entropy argument](ELEVEN_BOUND.md#3-projection-estimate-on-each-slab)
with \(q_*=9 b z\sqrt{28}<.042\),
\(u_*=D_*\sqrt{25}/(156-3)\), since \(8.8/\sqrt{t_-}<9\).
The coefficient \(A_*\) and the divisor \(\mathcal A-a_*\)
there use the actual bounds in each slab. Thus
\[
 D=C_{12}/(\mathcal A-a_*),\qquad
 \sigma\le D\sqrt{A_*/15},\qquad \sqrt{s^2+Z^2}\le A_*D/12 .
\]
The verifier excludes 4 slabs by shift, 33 by the full
fourth-moment test, 13 by the diagonal and 2 by entropy.
The remaining two give upper bounds .013941840166 and .012708042716
respectively, proving (1).

Replay with the command below, using Python and assertions enabled.
The [recorded output](nine_bound_replay.txt) includes the additional
medium length row, which is recomputed in this command.

~~~sh
python3 -B nine_bound.py
~~~
