# Spectral restrictions from a cubic polynomial

Consider a regular solution with \(\Lambda=-1,\ c=1,\ K>0\) on
\([0,T]\), with inward slopes \(\alpha=Q'(0)>0,\ \beta=-Q'(T)>0\).
Use \(m=T^{-1}\int G,\ a=(\alpha-\beta)/(2T)\). This \(a\)
is the linear coefficient of the affine warp factor with the same
two end slopes after mapping to \([-1,1]\). In particular
\[
 m=\frac{2T-\alpha-\beta}{6T},\qquad
 a=3\left\langle (2x/T-1)G\right\rangle ,
\]
where brackets denote uniform averaging on the interval.
The following constraints follow directly from the scalar equations.
The [exact algebra checks](verify_ads_pencil.py) are separate from
the spectral and inequality arguments.

**Every regular solution satisfies**
\[
 T>2\alpha-\beta,\qquad T>2\beta-\alpha,\qquad
 T>(\alpha+\beta)/2 .
 \tag{1}
\]
In particular \(|a|<m\), including for non-affine data. There is
also a quantitative separation. Put \(D=R^2+4Q-6QG,\ R=Q'\).
Then
\[
 (2T)^3 m(m^2-a^2)
   >54K\left(\int_0^T Q/D\,dx\right)^3
   >54K (T/18)^3 ,
 \qquad
 \boxed{\displaystyle K<864\,m(m^2-a^2)} . \tag{2}
\]
These inequalities constrain the extreme-slope regime. They do not
give an optimal angular bound at fixed \(m,a\).

## 1. Nested symmetric matrices

Write \(A=Q(\log G)'\), \(d=Q(\log(GP))'\),
\(L=P/G,\ J=K/(GP^2)\). From [the matching equations](MATCHING.md),
\[
 A'=2G-2+L,\quad d'=4G-2+J,\quad R'=6G-2,\qquad
 R(A+d)-A^2+Ad-d^2=Q(6G+L+J-4).
 \tag{3}
\]
Let
\[
 \begin{aligned}
 H_0&=(7R+2x)/3,& H_1&=(4R+2x)/3-A,\\
 H_2&=(R+2x)/3+A-d,& H_3&=(-2R+2x)/3+d,\\
 B_0&=6QG,& B_1&=QL,\qquad B_2=QJ,\qquad B_3=0 .
 \end{aligned}
\]
Use \(\dot f=Q f'\). Directly,
\[
 \dot H_{i+1}=B_i-B_{i+1},\qquad
 (\log B_i)^{\displaystyle\cdot}=H_i-H_{i+1},
                   \qquad 0\le i\le2. \tag{4}
\]
Define \(\mathcal J_1\) and its lower-right principal blocks
\(\mathcal J_2,\mathcal J_3\) by
\[
 \mathcal J_1=
 \begin{pmatrix}
 H_1&\sqrt{B_1}&0\\
 \sqrt{B_1}&H_2&\sqrt{B_2}\\
 0&\sqrt{B_2}&H_3
 \end{pmatrix}.
\]
For each block take \(S_i\) skew-symmetric with upper off-diagonal
entries \(-1/2\) times the corresponding entries of \(\mathcal J_i\)
and all other upper entries zero. With \(e_1\) the first coordinate
vector in the block, (4) gives
\[
 \dot{\mathcal J}_i=[S_i,\mathcal J_i]+B_{i-1} e_1e_1^{\mathsf T}.
 \tag{5}
\]
Consequently after rotation each block has a rank-one positive
derivative in \(x\). Explicitly take \(O_i\) orthogonal satisfying
\(\dot O_i=-O_i S_i\), with a finite limit at either end since
\(S_i/Q=O(Q^{-1/2})\) is integrable. Then
\[
 (O_i\mathcal J_i O_i^{\mathsf T})'
      =(B_{i-1}/Q)(O_i e_1)(O_i e_1)^{\mathsf T}.
\]

Every block has simple spectrum in the open interval and every
unit eigenvector has nonzero first component, by the three-term
recursion and strict positivity of each off-diagonal link.
For a simple eigenvalue \(\lambda\) with unit eigenvector \(v\),
differentiation of the eigenvalue equation and (5) give
\[
                  \lambda'=(B_{i-1}/Q)|v_1|^2>0 . \tag{6}
\]
Thus each ordered eigenvalue increases strictly. At each endpoint
the matrices are diagonal, with the diagonal entries strictly
decreasing on the left, strictly increasing on the right. The
increases of the ordered eigenvalues, listed from the smallest
eigenvalue of each block, are
\[
 \begin{array}{c|c}
  \text{block}&\text{increases}\\ \hline
  1&2T(m+a),\quad 2Tm,\quad 2T(m-a)\\
  2&T(1-m+a),\quad T(1-m-a)\\
  3&2T(1-2m).
 \end{array} \tag{7}
\]
Indeed for the first block the endpoint diagonals are
\((4\alpha,\alpha,-2\alpha)/3\) and
\((2T-4\beta,2T-\beta,2T+2\beta)/3\).
This proves (1).

An algebraic feature of (7) is that the product of all six increases
is \(2T^6 K_{\rm aff}\), where
\[
 K_{\rm aff}=8m(m^2-a^2)(1-2m)((1-m)^2-a^2)
\]
is the angular constant of the regular affine profile with these
slopes. The product formula alone does not compare \(K\) and
\(K_{\rm aff}\).

## 2. The cubic pencil and its roots

Fix a scalar parameter \(\lambda\) and set
\(u_i=\det(\lambda I+\mathcal J_{i+1})\) for \(i=0,1,2\),
with \(u_3=1\). Equation (5), or differentiation of the tridiagonal
determinant, gives
\[
 \dot u_i=B_i u_{i+1},\qquad
 u_i=(\lambda+H_{i+1})u_{i+1}-\dot u_{i+1} .
\]
For \(i=0,1,2\) this yields the same type of second order equation
\[
 \ddot u_i-(\lambda+H_i)\dot u_i+B_i u_i=0 .
\]
In particular the monic cubic \(u=u_0\) solves
\[
            Q u''-(\lambda+z_0)u'+6G u=0,\qquad
            z_0=(4R+2x)/3 . \tag{8}
\]
At each \(x\) the ordered roots \(v_1<v_2<v_3\) are real and
\(v_i'<0\) in the open interval by (6). Evaluation at a simple
root gives
\[
 \left(\log(-v_i')\right)'=\frac{v_i+z_0}{Q}
                  +2\sum_{j\ne i}\frac{v_j'}{v_i-v_j}.
 \tag{9}
\]
For example at the left end the roots are
\((-4\alpha,-\alpha,2\alpha)/3\). At the right they are
\((-2T-2\beta,-2T+\beta,-2T+4\beta)/3\).
Their sum is \(-R-2x\).

There is also a direct link to the mode used in the order count.
For the traceless matrix
\(\mathcal M=\mathcal J_1-(R+2x)I/3\), one has
\[
 \tfrac12\operatorname{tr}\mathcal M^2=D,\qquad
 \det\mathcal M=2QG(R-2A)-Q^3 G'''/G . \tag{10}
\]
The first follows by (3). For the second use
\(G''=G[Q A'-RA+A^2]/Q^2\) and differentiate once, then substitute
(3). Consequently
\[
 u=(\lambda+(R+2x)/3)^3-(\lambda+(R+2x)/3)D
                       +2QG(R-2A)-Q^3 G'''/G .
\]
This expresses the mode as the difference between a scalar expression
in the first derivatives and the cubic spectral invariant.

## 3. Products of the eigenvalue speeds

Let \(\Delta=\prod_{i<j}|v_i-v_j|\) be the positive product of the
three root gaps. In the standard basis the three columns
\(e_1,\mathcal J_1e_1,\mathcal J_1^2 e_1\) have determinant
\(B_1\sqrt{B_2}\). In the eigenbasis the absolute determinant is
\(\Delta\) times the product of the absolute first components of
the three unit eigenvectors. Squaring and using (6),
\[
             \prod_{i=1}^3(-v_i')\Delta^2
      =(6G)^3B_1^2 B_2=216K Q^3 . \tag{11}
\]
Likewise if \(w_1,w_2\) are the two increasing eigenvalues of the
second block, then
\[
           w_1' w_2' (w_2-w_1)^2=L^2 B_2=KQ/G^3.
 \tag{12}
\]
These formulas give further integral tests by Hölder's inequality.
In particular,
\[
 \begin{aligned}
 (2T)^3m(m^2-a^2)
 &\ge216K\left(\int_0^T\frac Q{\Delta^{2/3}}\,dx\right)^3,\\
 T^2((1-m)^2-a^2)
 &\ge K\left(\int_0^T\frac{\sqrt Q}{G^{3/2}(w_2-w_1)}\,dx\right)^2 .
 \end{aligned}
\]
Both inequalities are strict since equality would require
proportional speed functions for all branches in the block.
At the left endpoint only the largest eigenvalue has a positive
limiting speed, while at the right only the smallest does.
This follows from (6) and simplicity of the endpoint spectra.

By the discriminant of the traceless cubic in (10),
\(\Delta^2=4D^3-27(\det\mathcal M)^2\le4D^3\), with \(D>0\).
This proves the first bound in (2).

For the second, a bound using only \(-2\le Q''\le4\) suffices.
If \(R\ge0\) then \(R\le2(T-x)\). When \(x\ge R/4\),
Taylor's inequality applied a distance \(R/4\) to the left gives
\(Q\ge R^2/8\). When \(x<R/4\), it gives
\(Q\ge Rx-2x^2>Rx/2\), whence \(R^2/Q<4(T-x)/x\).
Reflection gives the corresponding inequalities if \(R\le0\).
Thus \(R^2/Q\le8\) on \([T/3,2T/3]\), and
\(R^2/Q\le4(T-x)/x\) on \((0,T/3]\), with the reflected bound
on the last third. Since \(G>0\),
\[
 \frac{Q}{D}>
 \begin{cases}
 x/(4T),& 0<x\le T/3,\\
 1/12,& T/3\le x\le2T/3,\\
 (T-x)/(4T),& 2T/3\le x<T .
 \end{cases}
\]
Integrating yields the bound \(T/18\), and (2) follows.

## 4. A test on infinitesimal profile variations

There is a separate obstruction to radial variations of a matched
profile. Work in a fixed interval normalization, and let a
differentiable family carry a nonzero regular mode \(W\), with
differentiability also in the smooth function topology. This
includes the actual \(W=G'''/G\) on non-affine profiles and the
regular normalized modes on a family of resonances. Set
\[
 Y=Q^2 W,\quad Z=Q^{7/4}W,\qquad
 ds=dx/\sqrt Q,\qquad \varphi=-\delta Q/Q .
\]
Then
\[
             \int (5\varphi-4\varphi_{ss})Z^2\,ds=0 . \tag{13}
\]
In fact (2) of the component analysis gives
\[
 Y''+VY=0,\qquad
 V=\frac{16G-2}{Q}-2(R/Q)^2
   =\frac{10}{3Q}+\frac83(R/Q)'+\frac23(R/Q)^2 .
\]
Using \(\delta G=-(Q\varphi)''/6\),
\[
 \delta V=\frac{2}{3Q}(5\varphi-4\varphi_{ss}).
\]
Vary the equation for \(Y\), multiply by \(Y\), subtract the
original equation times \(\delta Y\), and integrate in \(x\).
Boundary terms vanish since \(Y,\delta Y\) vanish quadratically
at both ends. The quotient \(\varphi\) is smooth there since the
zeros of \(Q\) are fixed and simple. This gives
\(\int Y^2\delta V\,dx=0\), which is (13).

Unless \(\varphi\equiv0\), the continuous function
\(5\varphi-4\varphi_{ss}\) must therefore take both signs.
Indeed if it vanished identically, multiply by \(\varphi\) and
integrate using \(\varphi_s=0\) at both ends to get
\(\int(5\varphi^2+4\varphi_s^2)=0\). In particular no pure
multiple of \(Q\) can be a nonzero tangent variation at fixed
interval, and the same exclusion holds on the entire open cone
\(5\varphi-4\varphi_{ss}>0\) and its negative. This criterion
alone makes no assertion about a general shooting direction.
