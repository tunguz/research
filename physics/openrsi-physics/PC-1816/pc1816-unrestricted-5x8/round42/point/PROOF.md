# A stronger lower bound on coherence at every spectrum

Alice's first four projective qutrit bases contain two occurrences each of perpendicular rays $u,v$. Let $w$ complete the frame. Allow arbitrary complex companion bases, any finite fifth Alice POVM, pure or mixed shared states and any finite family of finite Bob measurements. Singular Alice marginals already fail the [word test](../../round16/planes/PROOF.md). Scale the Alice marginal to $G_{ww}=1$ and rephase so that
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\ h&g&1\end{pmatrix},
 \qquad h,g\ge0 .
$$

**Theorem.** A perfect quantum strategy without a perfect classical strategy requires
$$
 0.558\le x,y\le0.61,\quad 0.058\le h,g\le0.10
 \quad\Longrightarrow\quad |c|>11/200 .
$$
All decimals denote rationals. This includes the full [Round 41 coherence domain](../../round41/point/PROOF.md) and increases its lower bound from $0.05$ to $0.055$. There is no spectral hypothesis.

In particular consider the trace-one marginal
$$
 \rho=\frac1{82}\begin{pmatrix}22&-1&3\\ -1&22&3\\3&3&38\end{pmatrix}.
$$
Its antisymmetric repeated coordinate has eigenvalue $23/82$. The remaining block has diagonal $(21,38)/82$ and off-diagonal $3\sqrt2/82$, giving the other eigenvalues $20/82$ and $39/82$. Here $G$ has $x=y=11/19$, $h=g=3/38$ and $c=-1/38$. The theorem excludes the **closed radius $1/50$ box** about this point in the maximum norm on $(x,y,h,g,\Re c,\Im c)$. The four real entries stay in the indicated ranges, and $|c|^2\le(1/38+1/50)^2+(1/50)^2<(11/200)^2$.

## Marginal boxes

Suppose $|c|\le C=11/200$ in this domain. Exchange anchors so that $x\ge y$. Divide $x$ and $h$ as in the table below. Each cell allows $0.558\le y\le x_+$ and the whole interval for $g$. Subscripts denote lower and upper endpoints.

The [verifier](verify.py) uses the exact bounds
$$
 \begin{aligned}
 D_- &=x_-y_- -C^2-x_+g_+^2-y_+h_+^2-2h_+g_+C,\\
 D_+ &=x_+y_+ -x_-g_-^2-y_-h_-^2+2h_+g_+C
 \end{aligned}
$$
on $\det G=xy-|c|^2-xg^2-yh^2+2hg\Re c$. Let $r$ be $(300/D_+)^{1/3}$ rounded down to millionths by integer bisection and put $M=rG$. The checker requires $0<D_0=r^3D_-\le D=\det M\le300$. It uses the [Round 41 entry and cofactor enclosures](../../round41/point/PROOF.md#six-boxes-and-a-variable-determinant) with this larger $C$. For example
$$
 (G^2)_{uw}=(x+1)h+cg,\qquad
 |\Im (G^2)_{uw}|\le Cg_+,\qquad
 |(G^2)_{uw}|\le (x_++1)h_++Cg_+ .
$$
Exchange $x,y$ and $h,g$ and conjugate $c$ for the opposite plane. The corresponding bounds for $M^2$ acquire the factor $r^2$.

## Combining both companion planes at one fifth outcome

For each companion plane the [local test](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases) proves an ordinary trace contradiction or gives a block of diagonal $(0.56,-1)$ with a nonnegative expectation on one member of each companion pair. The two numbers in each table entry bound the moduli of the off-diagonals for $(u,w)$ and $(v,w)$ in hundredths.

| $x$ | $h\in[.058,.068]$ | $h\in[.068,.078]$ | $h\in[.078,.088]$ | $h\in[.088,.100]$ |
|---|---|---|---|---|
| $[.558,.570]$ | $(18,24)$ | $(22,24)$ | $(24,24)$ | $(24,24)$ |
| $[.570,.585]$ | $(18,24)$ | $(22,24)$ | $(22,24)$ | $(24,24)$ |
| $[.585,.600]$ | $(18,26)$ | $(22,26)$ | $(22,26)$ | $(24,26)$ |
| $[.600,.610]$ | $(18,26)$ | $(22,26)$ | $(22,26)$ | $(24,26)$ |

For the first local test split $h$ in two, and for the second split $g$ in six. In each case the cuts in thousandths for an interval $[a,b]$ are $a+\lfloor j(b-a)/n\rfloor$, $0\le j\le n$. Only the local checks use these subdivisions and their own determinant normalizations. Scaling preserves the validity of the blocks. A reflection making the imaginary part of a second moment nonnegative also preserves the modulus of the local off-diagonal.

Use the full box for all subsequent tests. The [joint construction](../../round34/moment/PROOF.md#coupling-the-two-forms) combines the two local blocks into a witness $H$ admitting valid choices in all four bases. For $T=\operatorname{tr}(MH)<0$ each unit ray $f$ in a rank-one refinement of the fifth POVM must obey
$$
 T(Mf)^*H(Mf)+D f^*\operatorname{adj}(H)f\le0 .
$$
The [variable determinant argument](../../round38/moment/PROOF.md#coupling-at-each-fifth-outcome) uses $D_0$ in the lower endpoint of the adjugate multiplier and 300 in the upper endpoint. The [support calculation](../../round38/moment/supports.py) therefore accommodates either sign of the adjugate term and certifies bounds
$$
 300|f_v|^2\ge \tau |(Mf)_w|^2-\kappa |(Mf)_u|^2 .
$$
The [extra trace tests](../../round37/traces.py) and [equatorial inequalities](../../round39/upper/PROOF.md#closed-axis-and-outcome-tests) need only $D\le300$.

We also apply the [conditional test](../../round41/main/PROOF.md#additional-bounds-conditional-on-the-retained-axes) to all 16 boxes. The driver tries twelve alternatives to the first-plane diagonal and radius while keeping the opposite-plane block bound unchanged. An alternative supplies rows only when its endpoint checks pass and a common integer direction works on both first-plane axis patches. This permits stronger inequalities on particular axis pairs without assuming a stronger universal block bound.

For each pair of patches without a trace contradiction, the [sphere checker](../../round41/main/cover.cpp) certifies the applicable bounds on the full sphere of projected fifth rays. As in the [summation proof](../../round41/main/PROOF.md#summation-and-replay), they give a Hermitian $K$ supported on $(u,w)$ with $\operatorname{tr}(M^2 K)>300$ and $300|f_v|^2>(Mf)^*K(Mf)$ at every nonzero projection. At a zero projection the right side vanishes. Summing against the refined fifth POVM weights gives the contradiction $300\ge\operatorname{tr}(M^2K)>300$.

## Exact replay

Run `python3 -B round42/point/verify.py` from the project directory. The verifier defaults to four workers and accepts `JOBS`. It uses the unchanged [closed patch, integer and rounding checks](../../round41/main/PROOF.md#summation-and-replay) on all retained directions.

The reference run covered 1,249,236 local leaves and 6,765,009 final leaves, including 6,197,218 pointwise tests.
