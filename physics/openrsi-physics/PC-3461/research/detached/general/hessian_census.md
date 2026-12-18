# A strict interior maximum of the Kerr comparison at order four

**Computer-assisted counterexample to the universal curvature exclusion.**
For the [same-slope Kerr comparison](structural_slope.md), the ordered
non-affine matching surface contains a smooth point of order four,
with negative left sign, where
\[
 F=\tfrac23\big(\log K-\sqrt2\log K_{\rm aff}\big)
\]
has zero differential and **negative definite Hessian**. In particular
the necessary two-dimensional curvature inequality holds strictly in
every nonzero tangent direction there. This result resolves the
proposed exclusion negatively. The local argument does not establish
whether the component is attached to Kerr.

The normalization is \(c=1,\Lambda=-1\). The inward slopes sum to
one, \(h\) is the right slope and \(\ell\) the volume length. Some
outward-rounded enclosures from the certificate are

| Quantity | Center | Absolute error below |
|---|---:|---:|
| \(G_L\) | 0.01973093428860962541 | \(10^{-20}\) |
| \(P_L\) | 0.00085928107568895905 | \(10^{-20}\) |
| \(K\) | 0.00004714847804359093393 | \(10^{-23}\) |
| \(\ell\) | 2.00039774605526248557 | \(10^{-20}\) |
| \(h\) | 0.99926716494958126776 | \(10^{-20}\) |
| \(F\) | 1.96861105741229137374 | \(10^{-20}\) |

In the \((\ell,h)\) coordinates the two diagonal entries of
\(D^2 F\) are in \((-330875,-330874)\) and \((-1640042,-1640041)\),
the off-diagonal entry is in \((-635575,-635574)\), and
\(\det D^2 F>1.3869\cdot10^{11}\). Thus the sign of the determinant
has a large margin despite the disparate scales.

## Replay

From the PC-3461 directory with Python and python-flint, run

~~~sh
python3 -B research/detached/general/hessian_census.cert.py
~~~

The [certificate](hessian_census.cert.py) includes the proposed
center and all integration routines for the extremum. It imports
[the separate nodal count](hessian_nodal.py), which reuses
[the volume-coordinate series and tail tests](../../../verify_odd_peaks.py).
The replay used python-flint 0.6.0, Arb precision 352 bits and
Taylor degree 116 for the matching calculation. Assertions are
required. The numerical search described at the end is unnecessary
for verification. These are interval calculations with a written
proof, outside Lean.

## 1. A two-ended constraint system

Use the six real variables
\[
 b=(\log g_L,\log p_L,\log g_R,\log p_R,\log K,S),
\]
where \((g_i,p_i)=(G_i,P_i)\). Each integration starts in a local
inward coordinate with initial slope one. Following the
[regular equations](../../../UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes),
put
\[
 R=Q_x,\quad t=Q/R^2,\quad C=6G-2,\quad H=1-2tC,\quad
 a=RG_x,\quad d=R^2G_{xx},\quad e=R^3G_{xxx}/G .
\]
With \(x=0, R=1\) at the cap the other initial values are
\[
 G=g,\qquad a=p-2g(1-g),\quad
 d=K/(2gp)-2(1-g)(p-g),\quad e=-10d/3.
\]
The analytic power series are determined by
\[
 HG_t=a,\quad Ha_t=Ca+d,\quad Hd_t=2Cd+Ge,\quad
 tH e_t=-3e-10d+3Cte,\quad HR_t=CR,\quad Hx_t=R .
\]
In particular the coefficient of \(e\) at degree \(j+1\) uses
the just computed coefficient of \(d\) at degree \(j+1\), with
divisor \(j+4\). Use \(t=1/16^2\) at the left cut and \(1/10^2\)
at the right cut. Section 3 verifies validity to these cuts directly.

Now use proper distance \(ds=dx/\sqrt Q\). For
\[
 q=\sqrt Q,\quad A=qG_x,\quad r=R/q,\quad u=q^2G_{xx},\quad
 v=-q^3G_{xxx}/G
\]
the [polynomial system](../../../UNIFORM_SHOT.md#3-the-shooting-function) is
\[
 (G,A,r,u,v,q,x)'=
 (A,rA/2+u,6G-2-r^2/2,ru-Gv,10u-3rv/2,rq/2,q).
\]
The two initial states at the cuts are respectively
\((G,a/r,r,d/r^2,-e/r^3,R/r,x)\), with \(r=16,10\).
Propagate from each cut for time \(S/2\) toward the other cap.
Require the four equalities
\[
    E(b)=(G_L-G_R, A_L+A_R,r_L+r_R,u_L-u_R)=0 ,
\]
where subscripts here indicate **integration results at the cut
between the two halves**. No scale adjustment is needed for these
four quantities since they are invariant under positive volume
rescaling.

There is one more state to match, \(v_L=-v_R\). In these coordinates
\[
 \begin{split}
 P&=2G(1-G)+rA+u-A^2/G,\\
 P'&=2GA+2(r-A/G)u-Gv-rA^2/G+A^3/G^2,\\
 K&=G\{P(P''+rP'/2)-(P')^2\}-2G^2P^2+P^3 .
 \end{split}
\]
Differentiating the last expression along the polynomial system
gives \(K'=0\). To check its value at the caps, substitute
\(A=a/r,\ u=d/r^2,\ v=-e/r^3\) and take \(r\to+\infty\).
The constant term is \(2gp[d+2(1-g)(p-g)]\), precisely the input
\(K\) at either end. At fixed \((G,A,r,u)\),
\(\partial_v(P''+rP'/2)=A-rG\) by the polynomial equations. Thus
\[
            K_v=G\{P(A-rG)+2GP'\}.
\]
At a match of the first four states, the right state in the left
orientation has the same first four arguments and fifth argument
\(-v_R\). The code evaluates \(K_v\) on the interval hull between the
two fifth arguments, obtaining \(-0.125<K_v<-0.124\). Strict
monotonicity gives the fifth equality. This is why four equations
suffice in a full neighborhood of this root. Also \(P\) stays
positive since \(K\le0\) at any interior zero of \(P\).

Matching \(q\) requires \((1-h)q_L=h q_R\), so define
\[
 h=\frac{q_L}{q_L+q_R},\quad
 \ell=(1-h)x_L+hx_R,\quad m=\frac{2-1/\ell}{6},\quad z=\frac{1-2h}{2\ell}.
\]
The objective in the constraint calculation uses
\(K_{\rm aff}=8m(m^2-z^2)(1-2m)((1-m)^2-z^2)\).
These formulas define a smooth extension to a neighborhood,
since the factors are checked positive there. On \(E=0\),
positive rescaling to the stated slopes and uniqueness of
the interior initial value problem give one regular profile.
Conversely every nearby regular profile is represented by these
variables taking its actual proper time between the cuts. The
cuts are transverse since \(H>0\). The length of the time interval
between them is smooth in a smooth family of matched profiles.

## 2. Certified stationarity and the Hessian

Put \(M=DE\), use four multipliers \(\mu\) and solve
\[
 \mathcal R(b,\mu)=
   \begin{pmatrix}\nabla F-M^{\mathsf T}\mu\\E\end{pmatrix}=0,
 \qquad D\mathcal R=
   \begin{pmatrix}B&-M^{\mathsf T}\\M&0\end{pmatrix},\qquad
 B=D^2F-\sum_i\mu_i D^2E_i .
\]
The code takes the exact dyadic midpoints of ten stored decimal
strings as center \(c\), with radius \(r_0\) the dyadic midpoint
of \(10^{-43}\) in the max norm. For the closed box \(I\) of that
radius and \(P_0=(D\mathcal R(c))^{-1}\), Arb verifies
\[
 \|P_0\mathcal R(c)\|_\infty<r_0/10,\qquad
 \|1-P_0 D\mathcal R(I)\|_\infty<1/10 .
\]
The observed upper bounds were \(4.90\cdot10^{-66}\) and
\(4.50\cdot10^{-16}\), respectively. These inequalities give a
strict self-map and contraction \(z\mapsto z-P_0\mathcal R(z)\),
hence an exact root. The only floating-point step choices are
positive trial lengths. Each is checked using the series below,
and the final step covers the remaining interval.

Split \(M=(M_1,M_2)\) after its first two columns. The replay
gives \(2139<\det M_2<2140\), so the first two input coordinates
are regular coordinates on the solution surface. In particular
the linearized matching kernel is two-dimensional. A singular
return differential would give three independent regular left
variations and hence three elements of this kernel by differentiating
the regular cuts, impossible. For the correspondence between
regular linearized solutions and cap variations see
[the cap differential](../../../INTERIOR_SUPPORT.md#endpoint-calculation).

Define \(V\) by vertically stacking \(I_2\) and
\(-M_2^{-1}M_1\). The Hessian in the two free coordinates at
the root is \(D=V^{\mathsf T}BV\) by twice differentiating the
constraint. The interval test gives \(D_{11}<-0.129\) and
\(\det D>0.023\). Also
\(J=D_b(\ell,h)V\) has determinant between
\(4.10\cdot10^{-7}\) and \(4.11\cdot10^{-7}\).
This proves that both coordinates of the curvature test are
available here. The Hessian in those coordinates is
\(J^{-\mathsf T} D J^{-1}\). The code verifies negative
definiteness again after this change of basis.

## 3. Interval treatment of the differential equations

The cap and proper-time calculations each retain Taylor coefficients
in the step parameter \(z\in[0,1]\) up to \(N=116\).
A coefficient is itself a Taylor jet of total degree two in the
three input log variables at that end, including \(\log K\).
These are ordinary power coefficients. Conversion of diagonal
second powers to second derivatives multiplies them by two.
Products use the jet algebra truncated above degree two.
The norm is the coefficient sum weighted by
\((2^{-17})^{\rm degree}\), hence submultiplicative. The time
derivatives for the extra input \(S\) use the terminal vector
field divided by two. Differentiating that vector field gives
the mixed derivatives and dividing its time derivative by four
gives the second \(S\) derivative. Thus treating the time as fixed
during the three-variable jet integrations loses no derivatives.

Here is the tail argument implemented in `tail`. For component \(i\)
let \(Y_{i,k}\) bound the norm of its coefficient at degree \(k\)
and \(R_i=\sum_{k=0}^N Y_{i,k}\). For a candidate upper bound
\(d_i\) on the sum beyond \(N\), set
\[
 \begin{split}
 L_i&=Y_{i,N}+d_i,\\
 H_{ij}&=\sum_{0\le k,l\le N,\ k+l\ge N} Y_{i,k}Y_{j,l}
         +d_iR_j+d_j(R_i+d_i).
 \end{split}
\]
These bound the sums at degree at least \(N\) for a field and a
product of two fields. The bounds work also for every partial
tail. For step size \(b_0\) put \(b=|b_0|/(N+1)\). In the proper
time system each right side monomial gives an upper bound by
multiplying \(L_i\) or \(H_{ij}\) by \(b\) times the absolute
coefficient. The constant term contributes zero. This follows
immediately by integrating each power.

For the cap series ordered \((G,a,C,d,e,R,x)\), upper bounds
for the next tails are
\[
 \begin{array}{ll}
 f_G=bL_a+2|b_0|H_{CG}, & f_a=bL_d+2|b_0|H_{Ca},\\
 f_C=6f_G, & f_d=bH_{Ge}+2|b_0|H_{Cd},\\
 f_e=2|b_0|H_{Ce}+10f_d/(N+4),&
 f_R=2|b_0|H_{CR},\qquad f_x=bL_R+2|b_0|H_{Cx}.
 \end{array}
\]
Indeed the products with \(C\) at target degree \(j+1\)
have factors \((2k+i)/(j+1)\) for \(0\le k\le j\),
\(i=0,1,2\). The \(e\) equation has factor
\((2k+3)/(j+4)\) and the just computed next \(d\) divided by
\(j+4\) with coefficient \(-10\). These factors give the displayed
majorants. The code checks strict \(f_i<d_i\) in every row.
Induction bounds every partial tail starting from zero, giving
absolute convergence through the step and a uniform omitted tail
bound. The functions solve the ODE by the power recurrences,
with endpoint values by continuity. The same argument controls
the differentiated system, including the singular initial
germ by regular uniqueness. Each component's jet error is
inflated by the corresponding inverse weight for each coefficient.

The series verify \(G>0\) and \(R>0\) on the cap step and
\(G,q>0\) on proper-time steps by interval Horner evaluation on
four subintervals with the tail added. On the cap the extra
test \(2|b_0|(R_C+d_C)<1\) verifies \(H>0\). After matching, the
[volume-coordinate nodal check](hessian_nodal.md) uses the proven
enclosures for the logs and slopes \(2(1-h)/\ell,2h/\ell\) on
\([-1,1]\). It counts one zero of \(G''\) to the left of
\(-1+1/512\) and four to the right. There is no zero at the cut.
The [interlacing calculation](../../../ODD_PEAKS.md) follows from
\((G'')'=GW\) and \((Q^3W)'=-10Q^2G''\) with zero endpoint fluxes.
Between consecutive zeros of \(G''\) the flux is strictly monotone
and has one zero by Rolle's theorem for \(G''\). On each outer
interval strict monotonicity from the zero endpoint excludes
another zero. This gives exactly four interior zeros of \(W\).
The left axis value is strictly negative.

## 4. Optional numerical search

[The search driver](hessian_census.py) compiles
[the C++ shooting code](hessian_census.cpp) in a temporary directory
using the system C++17 compiler. It needs NumPy, SciPy and the
[stored roots](../../census_roots.csv.gz). Run

~~~sh
python3 -B research/detached/general/hessian_census.py
~~~

The default replays three zero-based data rows. Rows 112 and 2462
converge to the maximum from distinct starting levels. Row 2738
gives a numerical saddle. The scan estimates the tangent by two
right singular vectors of the five-state matching differential.
It refines a candidate using locally independent matching rows
and two projected gradient components. The proof above uses
neither numerical singular vectors nor a finite-difference Hessian.

Adding `--scan /tmp/hessian_rows.npy` writes diagnostics for
all 33,912 rows, with columns for row, input order and sign, six
shooting coordinates, length, slope fraction, estimated zero count,
objective, matching error, first-law error, left second derivative,
tangent gradient norm and a norm of the slope-coordinate derivative.
The scan does not classify or refine every candidate. The rigorous
conclusion concerns the single isolated critical point verified above.
