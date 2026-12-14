# A spectral exclusion for compact detached components

Work on the fixed interval \([0,1]\) with \(\Lambda=-1,\ c=1\).
Any compact detached component must contain a profile with a
nonzero regular linearized field preserving \(K\) and both slopes
of \(Q\), by [the support argument, §6](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).
Here is a necessary **strict index gap** at that profile.
It uses only the profile itself. In particular no differentiation
of a terminal shooting residual is needed.

Put
\[
 L=P/G,\quad J=K/(GP^2),\quad
 v=\int_0^x L,\quad v_*=v(1),\quad
 f=6G/L,\quad q=J/L,\quad D=QL,\quad
 c_0=1-G+L/4+3J/2>0.
\]
In this note \(q\) is a density. For a pair \(X=(A,B)\) of smooth
functions of \(v\) vanishing at least quadratically at both ends put
\[
 \begin{split}
 h[X]&=\int_0^{v_*}\left[
 \frac{A_v^2}{fD}+\frac{B_v^2}{qD}-
 \frac{A^2/f+(A+B)^2+B^2/q}{D^2}\right]\,dv,\\
 h_+[X]&=h[X]+4\int_0^{v_*}\frac{A^2}{c_0 fD^2}\,dv .
 \end{split}                                                     \tag{1}
\]
Use the negative index, the largest dimension of a linear subspace
on which the form is strictly negative definite.

**Theorem.** Let \(\mathcal J\) be the space of smooth regular
linearized fields at fixed interval, \(K\) and both slopes. If
\(\dim\mathcal J\ge1\), then
\[
                  \operatorname{ind} h\ \ge\
                         \dim\mathcal J+\operatorname{ind} h_+
                           +\operatorname{null} h_+ .            \tag{2}
\]
Here nullity is the dimension of the radical of the polarized
form on the indicated smooth pairs. Thus a region with equal
indices cannot contain a whole compact detached component. For
a concrete example, **no profile** admits that field under the
pointwise conditions
\[
 u=v/v_*,\quad d=u(1-u),\quad \Pi=D/(v_*d),\qquad
 |f-3/5|,\,|q-4/5|,\,|\Pi-1/2|\ \le 1/60 .                      \tag{3}
\]
Use the continuous endpoint limits. This example around the
lower homogeneous profile \(G=1/6\) illustrates the constants.
There is no assertion that all profiles of any order satisfy (3).
The proof is analytic, with [exact checks](verify_slope_index.py),
outside Lean.

## 1. A symmetric system from the cumulative densities

Use the full real time line with \(dx/dt=Q\), fixing the origin
at a common interior volume point. Write a dot for \(d/dt\),
and put
\[
 C_{-1}=-4Q,\quad C_0=6QG,\quad C_1=QL,\quad C_2=QJ .
\]
The [log equations](ADS_PENCIL.md#1-nested-symmetric-matrices)
give a tridiagonal system
\[
 (\log|C_i|)^{\displaystyle\cdot\cdot}=(M C)_i,\qquad
 M=\begin{pmatrix}
 1/2&1&0&0\\ 1&4/3&1&0\\ 0&1&-2&1\\0&0&1&-2
 \end{pmatrix}.
\]
The integrals of all \(C_i\) have zero first variation.
Indeed the first integral is \(-4\), the second follows from
\(Q_{xx}=6G-2\) and the fixed slopes, and the last two follow
by integrating the log fluxes. Define, at fixed \(t\),
\[
 C_i z_i=\delta\!\int_{-\infty}^t C_i,\qquad
 w_i=C_i\dot z_i .
\]
These formulas apply to a linearized solution even when there is
no curve of exact solutions through it. For example one may use
an arbitrary smooth extension with these first fields and fixed
slopes, imposing the equations only through first order.

Here and below the functions \(z_i\) extend smoothly in \(x\) up
to each cap. In fact put \(a=\delta Q\) at fixed \(x\), so that
\(a=O(Q^2)\). The variation of \(x\) at fixed \(t\), divided by
\(Q\), is a primitive of \(a/Q^2\) in \(x\). The other cumulative
integrals are ordinary integrals of smooth functions \(C_i/Q\)
in \(x\), with stationary total integrals. Their variations are
\(O(Q)\) at both ends. In particular \(w_i=O(Q^2)\), and
\(w_{-1}=-4a\).

Since \(\delta\log|C_i|=\dot z_i+(\log|C_i|)^{\cdot} z_i\),
integration of the linearized equations from the left gives
\[
 \dot w_i=C_i\sum_j M_{ij} C_j(z_j-z_i).
\]
The integration constant vanishes since the limits of
\((\log|C_i|)^{\cdot}\) are the fixed signed slopes.
Symmetry gives \(\sum_i w_i=0\). Set \(p_i=\sum_{j=i}^2 w_j\)
for \(i=0,1,2\), and \(p_{-1}=p_3=0\). Then \(p_0=4a\), and
\[
 \dot p_i=C_{i-1}C_i(z_{i-1}-z_i),\qquad
 \left(\frac{\dot p_i}{C_{i-1}C_i}\right)^{\cdot}
   =\frac{p_{i-1}-p_i}{C_{i-1}}-\frac{p_i-p_{i+1}}{C_i}.       \tag{4}
\]

Take \(A=p_1,\ B=-p_2\). These coincide with the second
primitives of \(\delta f,\delta q\) in the support argument.
Indeed \(\dot v=C_1\), and \(A_v=C_0(z_0-z_1)\) is the
variation at fixed \(v\) of the cumulative integral of \(C_0\).
Its derivative in \(v\) is \(\delta f\). Likewise
\(B_v=C_2(z_2-z_1)\) gives \(\delta q\).
For \(X=(A,B)\) the last two rows of (4), tested against any
pair \(Y\) in (1), give the polarized identity
\[
        h(X,Y)=-4\langle a,Y_1\rangle,\qquad
        \langle s,r\rangle=\int_0^1\frac{sr}{6Q^2G}\,dx
                           =\int_0^{v_*}\frac{sr}{fD^2}\,dv .   \tag{5}
\]
Here \(Y_1\) is the first entry of the pair. Boundary terms vanish
by quadratic vanishing. The first row gives the scalar equation
\[
 T a=A,\qquad T a=-Q a_{xx}+(R+F)a_x+(4-6G)a,\qquad
 R=Q_x,\quad F=Q(\log G)_x .                                   \tag{6}
\]
If \(a=0\) then \(\delta G=0\) at fixed \(x\) by \(Q_{xx}=6G-2\),
and the first log flux gives \(\delta L=0\), hence \(\delta P=0\).
Thus the nonzero field has \(a\ne0\).

## 2. A positive lower bound for the scalar equation

The zeroth-order coefficient in (6) need not have a prescribed
positive sign from \(0<G<1\). Instead put
\[
             \phi=Q^{1/4}G^{5/4},\qquad H=Q(\log(GP))_x .
\]
Then the exact identity is
\[
 \boxed{\displaystyle
 \frac{T\phi}{\phi}
 =c_0+\frac1{16Q}
 (R,F,H)
 \begin{pmatrix}7&5&-12\\5&19&-12\\-12&-12&24\end{pmatrix}
 (R,F,H)^{\mathsf T}.}                                        \tag{7}
\]
Indeed \(Q(\log\phi)_x=(R+5F)/4\). Use the equations for \(R,F\)
and the completed energy identity
\(R(F+H)-F^2+FH-H^2=Q(6G+L+J-4)\).
The leading principal minors of the integer matrix are
\(7,108,288\). The operator is symmetric for the weight in (5).
Integration by parts gives
\[
 \langle a,Ta\rangle
      =\int_0^1\frac{\phi^2}{6QG}\big((a/\phi)_x\big)^2 dx
           +\langle a,(T\phi/\phi)a\rangle
      \ \ge\ \langle a,c_0 a\rangle>0 .                         \tag{8}
\]
All boundary terms vanish since \(a=O(Q^2)\). In particular
\(h[X]<0\) by (5). Also, on each positive nodal interval of \(a\),
\(a/\phi\) has a positive interior maximum where \(A=Ta>0\).
The negative version holds as well. Thus \(A\) must have at
least as many sign changes as \(a\).

For any \(Y\) with \(h_+[Y]<0\) and any real \(s\), completing
the square using (5) and (8) gives
\[
 h[Y+sX]\le h[Y]-8s\langle a,Y_1\rangle
                  -4s^2\langle a,c_0a\rangle\le h_+[Y]<0 .
\]
The same estimate for a nonzero \(Y\) in the radical of
\(h_+\) also gives \(h[Y+sX]<0\). For \(s\ne0\) this follows
from strictness of the first inequality in (8), since
\(a/\phi\) is nonconstant by its zero endpoint limits. For
\(s=0\) the correction term in (1) is strictly positive on \(Y\).
Indeed if \(Y_1=0\), testing against \((\psi,0)\) with arbitrary
compactly supported \(\psi\) gives \(Y_2=0\) as well.
The map from the field to \(X\) is linear and injective by
(5)–(8). The argument applies to every nonzero field in
\(\mathcal J\), so the whole image adds independent negative
directions to the sum of a negative subspace of \(h_+\) and its
radical. This proves (2) once the upper index is known to be finite. One may sharpen \(h_+\) by replacing
\(c_0\) with the larger function in (7).

## 3. Finite-dimensional comparison and the example

In \(u\) coordinates, up to the common factor \(1/v_*^2\),
the derivative and potential terms of \(h\) are
\[
 \int_0^1\left[\frac{X_u^{\mathsf T}D_0X_u}{d}
                  -\frac{X^{\mathsf T}N X}{d^2}\right]du,
 \quad D_0=\frac1\Pi
 \begin{pmatrix}1/f&0\\0&1/q\end{pmatrix},\qquad
 N=\frac{v_*}{\Pi^2}\begin{pmatrix}1+1/f&1\\1&1+1/q\end{pmatrix}.
\]
The corresponding matrix \(N_+\) subtracts \(4v_* /(c_0 f\Pi^2)\)
from the first diagonal entry of \(N\).
The scalar comparison eigenvalues for the two weights are
\(\lambda_j=(j+1)(j+4)\), \(j=0,1,\ldots\).
Indeed for \(X=d^2 P\),
\[
 -d^2(X_u/d)_u=d^2(4P-3d'P'-dP'').
\]
The right-hand operator on \(P\) is triangular on polynomials,
with these distinct diagonal entries. Its monic eigenpolynomials
are orthogonal with weight \(d^2\) by integration by parts and
complete by polynomial density. For a smooth quadratically
vanishing function the derivative energy is the inner product
against the displayed operator with weight \(1/d^2\), so expansion
in this basis proves the comparison on every mode. Since \(D_0\)
is uniformly positive and \(N\) bounded on each given profile,
both indices are finite.

For example choose constant symmetric bounds in the quadratic
form order \(0<D_-\le D_0\le D_+\),
\(N\le N^{\rm up}\), \(N_+\ge N^{\rm lo}\). The sum of negative
indices of \(\lambda_jD_- - N^{\rm up}\) bounds \(\operatorname{ind}h\)
from above. The analogous sum for \(\lambda_jD_+ - N^{\rm lo}\)
bounds \(\operatorname{ind}h_+\) from below. For a lower bound
one may also restrict to just the second coordinate, where the
correction vanishes.

In (3) denote the interval endpoints for \(f,q,\Pi\) by
\(f_\pm,q_\pm,r_\pm\). Put \(v_\pm=6/(3+f_\mp)\).
Indeed \(v_*=6/(3+\int_0^1 f\,du)\) by integrating the log
flux for \(G\). Take
\[
 D_-=\operatorname{diag}(1/f_+,1/q_+)/r_+,\qquad
 N^{\rm up}=\frac{v_+}{r_-^2}
        \begin{pmatrix}1+1/f_-&1\\1&1+1/q_-\end{pmatrix}.
\]
The smaller generalized eigenvalue is less than 4 and the
larger is strictly between 4 and 10. Thus the upper index is one.
In the second coordinate alone use \(D_+=1/(r_-q_-)\) and
\(N^{\rm lo}=v_-(1+1/q_+)/r_+^2\). The generalized eigenvalue is
strictly above 4. Hence both indices are one, proving the
exclusion. This is a sufficient local test. The strict gap has
not been ruled out globally.

## 4. Calibration at every homogeneous resonance

There is a useful independent check of the coefficients and of
the length scale in §3. On a lower homogeneous background put
\(G=m,\ b=1-3m>0,\ L=2-2m,\ J=2-4m\). Here \(x=u,\ Q=bd\),
\(v_*=L,\ \Pi=b\). In mode \(j\) write \(s=b\lambda_j\).
Then \(T\) acts as \(s+4-6m\) by (6). Eliminate \(a\) **exactly**
in (5), without using the lower bound (8). Multiplication of
the two rows by positive constants gives the matrix
\[
 \begin{pmatrix}
 s-L(1+f)+4L/(s+4-6m)&-Lf\\
 -Lq&s-L(1+q)
 \end{pmatrix},\qquad
 \det=\frac{s(s+2-6m)(s+2m-4)}{s+4-6m}.
\]
The determinant can vanish only for \(s=4-2m\) in the given range. With
\(j=n+1,\ l=n+3\), this gives exactly
\(b=10/(3l(l+1)-8)\), the known resonance values. Mode \(j=0\)
would give \(m=0\). Thus the symmetric system retains the
expected degeneracies, which must be allowed on the affine
boundary. The verification also checks the first resonance
directly by varying \(G\) by the shifted degree-three Legendre
polynomial and integrating twice.

## 5. Improving the comparison using one test function

The first box (3) is just a check. In fact
\(G^6=Kf^3/(216q)<(3/14)^6\) there, so the original mode
equation already excludes nonzero modes by integration. The
following refinement works above that scalar threshold, where
the first upper index estimate can be too large.

For any smooth quadratically vanishing test \(\psi\ne0\) and
\(0<\eta<1\), define
\[
 h_\psi[Y]=h[Y]+4\eta\,
        \frac{\langle\psi,Y_1\rangle^2}{\langle\psi,T\psi\rangle}.
\]
**One can replace the left side of (2) by
\(\operatorname{ind}h_\psi\).** Indeed for every real \(r\),
\[
 \begin{split}
 &h[Y+X]+8\langle r\psi,Y_1+A\rangle-4\langle r\psi,T(r\psi)\rangle\\
 &\quad=h[Y]+8\langle r\psi-a,Y_1\rangle
                 -4\langle r\psi-a,T(r\psi-a)\rangle
      \le h_+[Y].
 \end{split}
\]
Maximizing over \(r\) gives the rank-one correction with factor
one. Take the convex combination with weight \(1-\eta\) on the
uncorrected bound of §2, which is strict for nonzero fields.
For \(X=0\) and nonzero radical \(Y\), the uncorrected bound is
also strict. This proves the assertion. The same proof allows
\(r\psi\) to range over any finite-dimensional test space.

Here is a second explicit exclusion. Require
\[
 |f-1|,\quad |q-2/3|,\quad|\Pi-1/4|\ \le 1/150,\qquad
 c_0\ge2,\qquad
        \int T\psi\,dv\le4\int\psi\,dv,\qquad \psi=fD^2.         \tag{9}
\]
The last comparison uses just one integral of profile data.
All these inequalities hold strictly at the homogeneous
\(G=1/4\), where \(T\psi=(7/2)\psi\).
We claim there is no nonzero fixed-slope field in (9).

Use \(D_-,N^{\rm up}\) from §3 with the new bounds and put
\[
 D_+=\operatorname{diag}(1/f_-,1/q_-)/r_-,
 \qquad N^{\rm lo}=\frac{v_-}{r_+^2}
       \begin{pmatrix}1+1/f_+&1\\1&1+1/q_+\end{pmatrix}
       -\frac{2v_+}{f_- r_-^2}E_{11},
\]
where \(E_{11}\) is one in its first diagonal entry and zero
elsewhere. Then \(N_+\ge N^{\rm lo}\).
Take \(\eta=9/10\). Since \(\langle\psi,A\rangle=\int A\,dv\),
the correction to \(v_*^2h\) is at least
\[
       \frac{\eta v_-}{f_+r_+^2}
       \frac{(\int_0^1 A\,du)^2}{\int_0^1 d^2\,du}.
\]
This adds \(c E_{11}\) in the constant polynomial mode alone,
where \(c=\eta v_-/(f_+r_+^2)\). The exact comparisons are
\[
 \begin{array}{rcl}
 \det(4D_- -N^{\rm up}+c E_{11})&<&0,\\
 \det(10D_- -N^{\rm up})&<&0,\\
 18D_- -N^{\rm up}&\succ&0,\\
 \det(10D_+-N^{\rm lo})&<&0 .
 \end{array}
\]
Thus the upper index estimate for \(h_\psi\) is two. The last
line gives a negative direction for \(h_+\) at both \(j=0,1\)
using the comparison from above. This contradicts the required
gap. Without the correction the first comparison matrix would
be negative definite, giving an upper estimate of three instead.
This local calculation does not assert the presence of non-affine
profiles in (9).
