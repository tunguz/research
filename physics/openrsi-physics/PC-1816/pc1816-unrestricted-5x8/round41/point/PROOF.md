# A lower bound on the coherence between the two repeated rays

Let Alice have two projective qutrit bases through each of two perpendicular rays $u,v$. Write $w$ for their common perpendicular. Allow arbitrary complex companion bases, any finite fifth Alice POVM, pure or mixed shared states and any finite family of finite Bob measurements. Singular Alice marginals already fail the [word test](../../round16/planes/PROOF.md). Scale the Alice marginal to $G_{ww}=1$ and rephase so that
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\ h&g&1\end{pmatrix},\qquad h,g\ge0 .
$$

**Theorem.** At every spectrum, a perfect quantum strategy with no perfect classical strategy requires
$$
 0.59\le x,y\le0.61,\quad 0.075\le h,g\le0.10
 \qquad\Longrightarrow\qquad |c|>1/20 .
$$
All decimal endpoints are exact. This is a constraint on the coherence between the repeated rays, independent of the phase of $c$.

At $x=y=3/5$, $h=g=2/23$, $c=0$, the antisymmetric coordinate has eigenvalue $69/115$ and the remaining two eigenvalues are $65/115,119/115$. Thus the trace-one spectrum is $(65,69,119)/253$. The theorem excludes the entire **closed radius $1/100$ box** about this point in the maximum norm on $(x,y,h,g,\Re c,\Im c)$. Indeed $[2/23-1/100,2/23+1/100]\subset[0.075,0.10]$, and both parts of $c$ bounded by $1/100$ imply $|c|^2\le2/10000<1/400$.

## Six boxes and a variable determinant

Suppose all four real entries lie in the stated intervals and $|c|\le C=1/20$. Exchange the repeated rays to assume $x\ge y$. Split $x$ at $0.60$, allowing $y\in[0.59,x_+]$. Here and below subscripts denote lower and upper endpoints. Split $h$ at $0.083,0.092$, allowing the full $g$ interval in every box. This covers the whole domain with six boxes.

Since
$$
 \det G=xy-|c|^2-xg^2-yh^2+2hg\Re c ,
$$
the following are lower and upper bounds respectively.
$$
 \begin{aligned}
 D_-&=x_-y_- -C^2-x_+g_+^2-y_+h_+^2-2h_+g_+C,\\
 D_+&=x_+y_+ -x_-g_-^2-y_-h_-^2+2h_+g_+C .
 \end{aligned}
$$
Round $(300/D_+)^{1/3}$ down to millionths by integer bisection and call the result $r$. For $M=rG$ the [verifier](verify.py) checks $0<D_0=r^3D_-\le D=\det M\le300$.

The entry bounds come directly from
$$
 \begin{aligned}
 (G^2)_{uu}&=x^2+h^2+|c|^2,&
 (G^2)_{ww}&=1+h^2+g^2,\\
 (G^2)_{uw}&=(x+1)h+cg,&
 (G^2)_{uv}&=(x+y)c+hg .
 \end{aligned}
$$
Exchange $x,y$ and $h,g$ and conjugate $c$ for the other plane. Thus $|\Im(G^2)_{uw}|\le Cg_+$, and $(x_++1)h_++Cg_+$ bounds the modulus as well as the real part. The checker multiplies the respective bounds for $G,G^2$ by $r,r^2$. It uses the same interval rules for the cofactors $r^2(x-h^2)$, $r^2(hg-c)$ and $r^2(xg-\bar c h)$, including the lower bound $r^2\max(0,x_-g_- -Ch_+)$ for the modulus of the last one.

## Coupling both planes at one fifth outcome

For each plane the [local axis test](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases) gives an ordinary trace contradiction or a block with diagonal $(0.56,-1)$. Its off-diagonal modulus is bounded by the corresponding entry of the following pairs in hundredths. Each pair lists the $(u,w)$ bound first and the $(v,w)$ bound second.

| $x$ | $0.075\le h\le0.083$ | $0.083\le h\le0.092$ | $0.092\le h\le0.10$ |
|---|---|---|---|
| $[0.59,0.60]$ | $(18,21)$ | $(20,21)$ | $(21,21)$ |
| $[0.60,0.61]$ | $(17,23)$ | $(19,23)$ | $(20,23)$ |

Only for the local $(v,w)$ test, split $g$ at $0.083,0.092$ and recompute the bounds, including the normalization, on each piece. Rescaling the marginal does not change the admissible local blocks. Their bounds are common to all pieces. Reflecting a Bloch coordinate to make the imaginary part of the second moment nonnegative in a local proof preserves these moduli when the reflection is undone.

Now use the full six boxes with their original normalization. Combine the two local blocks by the [joint Schur construction](../../round34/moment/PROOF.md#coupling-the-two-forms). For each refined fifth ray $f$, a Hermitian witness $H$ with one negative eigenvalue, valid selections in all four old bases and negative marginal trace $T=\operatorname{tr}(MH)$ requires
$$
 T(Mf)^*H(Mf)+D f^*\operatorname{adj}(H)f\le0 .
$$
The [variable-determinant proof](../../round38/moment/PROOF.md#coupling-at-each-fifth-outcome) applies. In particular [supports.py](../../round38/moment/supports.py) uses $D_0$ at the lower endpoint of the adjugate multiplier and 300 at the upper endpoint. This handles either sign of the adjugate term. The resulting axial inequalities and ordinary pointwise rows lower-bound $300|f_v|^2$ after multiplying by the squared norm of the projection of $Mf$ to $(u,w)$. The [extra joint trace tests](../../round37/traces.py) and the [equatorial rows](../../round39/upper/PROOF.md#closed-axis-and-outcome-tests) use only the upper bound $D\le300$.

The [sphere checker](../../round39/cover.cpp) verifies a trace contradiction or a pointwise contradiction on every remaining pair of axis patches. In the latter case, the common affine function below the maximum of the rows yields a Hermitian $K$ supported on $(u,w)$ with $\operatorname{tr}(M^2K)>300$. Summing over the complete refined POVM gives $300>\operatorname{tr}(M^2 K)$, an impossibility. The [closed patch and integer checks](../../round37/main/PROOF.md#exact-replay) are unchanged.

Run `python3 -B round41/point/verify.py` from the project directory. The reference run covered 1,430,271 local leaves and 1,706,175 final leaves, including 1,461,689 pointwise tests. The verifier defaults to four workers and accepts `JOBS`.
