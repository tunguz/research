# A global upper bound at order three

Take ordered axes and \(\Lambda=-1,\ c=1\).
The order-three supremum \(M_3\), over **all** components, satisfies
\[
 0.0427656803818467402 \le C_3\le M_3 < 0.042767332784 .
\]
The lower estimate comes from [the certified local peaks](ODD_PEAKS.md).
The upper estimate reduces the previous gap to the next resonance
by a factor of more than 300. This comparison alone allows \(M_3>C_3\).
The [global proof](THREE_GLOBAL.md) now establishes equality by
adding a volume-coordinate estimate and a larger chart.

## The coefficient left by the singular equation

Use the notation of [the resonant Jacobi proof](FIVE_JACOBI.md)
with \(n=3,\ l=6,\ \lambda=42,\ \mu=30,\ b=5/59,\ m=18/59\).
Suppose \(k=\log(K/K_3)\ge0\) and use **zero shift**,
\(\sigma^2=T/b\). The homogeneous case has \(T=0,\ k=0\).
For every other profile \(T>0\) by the integrated entropy.
Put
\[
 E=3c_b,\qquad \eta=\sqrt{13}P_6,\qquad
 J_0=(1-e^{-k})\langle e^j\rangle_x/b^2\ge0 .
\]
The mean identities give
\(\langle S_0\rangle_x/b^2=E\sigma^2-J_0\).
All estimates (1) and (2) in that proof hold without the shift.
The phase bounds are \(.43<h<1.06,\ |w|<10,\ -1<e<2.40\).
Use [the order phase estimate](ORDER_PHASE.md) for the upper end
and the same length calculation as at order five for the lower.
The polynomial test at the smaller cutoff \(K_3(1-10^{-6})\) gives \(u<5.1 b\), hence \(e^u<1.55\).
Use \(A=1.55\) in the pointwise test for
\(\langle e^2\rangle_x\le1.55c_b b^2\sigma^2\).

Use degrees \(3,0,1,2\) in the trial matrix.
Subtract \(N_6 P_6\) from the adjoint source, where
\(N_6=-10329600/1467389\) and \(N=|N_6|\).
Normalize the free coefficient by \(\langle B P_6\rangle=0\).
The [shared matrix driver](five_jacobi.py) checks the identities
and both matrix signs with [two blocks of 143 integers](three_jacobi_coefficients.txt),
five Chebyshev coefficients per polynomial and the same scaling as at order five.
It also checks \(60<j_*=-\beta B<120\) by exact polynomial root counting.
The first block \(.43\le h\le.70\) includes the residual with
\(.002\) slack per diagonal weight and is impossible since
the true \(k\) correction is nonnegative. On \(.70\le h\le1.06\)
we reserve \(36 S_0\), leaving
\[
 D=36 E b^2\sigma^2+
   \langle(j_*-36)(1-e^{-k})e^j\rangle_x
 \ge b^2(36 E\sigma^2+24J_0).
\]
Divide the nodal inequality by the squared top coefficient as
in [the order-five argument](FIVE_JACOBI.md#2-keeping-the-obstructing-legendre-coefficient).
For \(Y=\langle t\eta F\rangle\) we obtain
\[
 \sigma^2\le L\langle t\eta e\rangle/b,\qquad
 Y\ge y\sigma^2+aJ_0,\qquad
 L=\frac{N}{36E\sqrt{13} b},\quad y=1/L-\sqrt{13}c_b b,\quad
 a=24\sqrt{13}b/N.
\]
The second estimate keeps the positive excess in \(D\) and uses
\(0\le e-f\le e^2/(1+e)\).

## A single test for the high mode

Start at \(z=L\sqrt{13c_b/(1-b)}<.55\).
With \(q=(1-b)[z+\sqrt{4c_b(1/12+.4bz)}]\),
each Cauchy update takes
\[
 z\longleftarrow L\sqrt{c_b\left(
 \frac{1+qz}{\max(.70,1-qz)}+13\cdot1.6 bz\right)} .
\]
After five steps \(\sigma<.196\).
For each subsequent bound \(z\), recompute \(q\) and use
\[
 \begin{aligned}
 h_-&=1-qz,\quad M=(1+qz)/h_-,\quad
 G_*=\sqrt{2M^3/3}\,\sqrt{(1-b)^2\,1.55c_b+q^2+2qz}/h_-,\\
 u_*&=(6\sqrt{13}/h_-+7.3G_*\sqrt{42M})/(42-2/h_-).
 \end{aligned}
\]
As in [the flux projection](FIVE_JACOBI.md#3-projection-with-the-volume-measure),
\(|V|=|\langle t\eta U\rangle|\le u_*\sigma^2\).
Put \(w_*=y-.4u_*>0\).

For \(c>0\) test the three remainders of \(S_0\) with the dual
variables \(bc\eta(1,-3,3)\), respectively. If \(d_0=3bc\sqrt{13}<1\)
and \(C=1+d_0/(3(1-d_0))\), the quadratic cost is at most
\(15 C M b^2 c^2\) since \(t\le M\). The linear term is
\(30b^2 c(Y-.4V)\). Thus
\[
      (30cw_*-E)\sigma^2+(1+30ca)J_0\le15 C M c^2.                \tag{1}
\]
First use \(c\) rounded up from \(E/(15w_*)\), drop the \(J_0\)
term and take the positive square root to update \(z\). Four passes
give \(\sigma<.088\). Then take \(c\) rounded up from \(E/(30w_*)\)
and drop the first term instead. Since
\(\langle e^j\rangle_x=1-4mb\sigma^2/\beta\), this gives
\[
 1-e^{-k}\le
 \frac{15b^2 C M c^2}{(1+30ca)(1-4mbz^2/\beta)} .
\]
The resulting uniform rational bound gives
\(M_3/K_3<1.000048779385\) and the stated absolute upper bound.
The proof only limits the possible heights of competing profiles.
See [the separate disk result](THREE_PATH.md) for the attached peak.

Run the following with assertions enabled, SymPy and a C++17 compiler.

~~~sh
python3 -B five_jacobi.py --order 3 --jobs 4
python3 -B three_bound.py
~~~

The [matrix replay](three_jacobi_replay.txt) records 2,235,574
interval visits. The [rational verifier](three_bound.py) checks
the remaining estimates and rounds outward at each pass.
See [its output](three_bound_replay.txt). These arguments are outside Lean.
