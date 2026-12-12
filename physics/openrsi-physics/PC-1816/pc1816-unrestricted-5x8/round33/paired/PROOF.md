# Both companion planes at the same fifth outcome

For the [symmetric family](../README.md) this proof covers $189/200\le C\le191/200$, including $19/20$. The four companion bases can be arbitrary complex bases. The fifth Alice measurement and any finite collection of Bob measurements can be arbitrary finite POVMs. The proof uses the marginal alone, including for a mixed shared state.

The key step is to keep the fifth ray $f$ fixed. A test on $(v,w)$ bounds one coordinate of $Gf$. A simultaneous test in both planes then turns that bound into seven extra inequalities on $(u,w)$. Only after these pointwise tests do we use completeness of the fifth POVM.

## Marginal and necessary word inequalities

Write $G=21\rho_A$ in the frame $(u,v,w)$ and put $s=1-C\in[9/200,11/200]$. Then
$$
 G=\begin{pmatrix}x&c&h\\c&x&h\\h&h&W\end{pmatrix},
 \quad x=(11+5s)/2,\quad c=(-1+5s)/2,\quad h=5\sqrt{s(1-s)/2},\quad W=10-5s.
$$
The corresponding entries of $G^2$ are $(61+75s)/2,(-11+75s)/2,15h,100-75s$. Also $\det G=300$.

If there is no perfect classical strategy, every word must be excludable. Refine the fifth measurement into $\omega_f ff^*$, where $\sum_f\omega_f ff^*=I$. Whenever a Hermitian $H$ with one negative eigenvalue has nonnegative compression to a selected perpendicular in each old basis, the [word determinant inequality](../schur/PROOF.md#the-same-fifth-outcome) gives, for **each** $f$ and $T=\operatorname{tr}(GH)<0$,
$$
 T(Gf)^*H(Gf)+300 f^*\operatorname{adj}(H)f\le0. \tag{1}
$$
Its sum over $f$ gives $T\operatorname{tr}(G^2H)\le-300\sigma_2(H)$. Different old words may be selected for different tests at the same $f$.

## First cover of two old axes

For plane $(i,w)$ and the other repeated coordinate $j$, take the north Bloch pole to be $w$. Use
$$
 F(n,t)=\begin{pmatrix}-n_z-t&n_x+\mathrm i n_y\\n_x-\mathrm i n_y&n_z-t\end{pmatrix},\qquad t\ge0.
$$
For an old qubit axis $A$, $|n\cdot A|\ge t$ ensures there is a companion $g$ with nonnegative expectation. Select its mate, whose perpendicular is $\operatorname{span}(j,g)$.

If $n_z\ge t$, extend $F$ by zero on $j$ and select $i$ in both remaining bases. An ordinary contradiction requires $\Delta=\|n\|^2-t^2>0$, both negative traces positive, and their product greater than $300\Delta$. For the first trace a lower bound is
$$
 (n_z+t)x_{\min}-(n_z-t)W_{\max}-2n_x h_{\rm end},
$$
where the endpoint maximizes $n_xh$. Use the corresponding entries of $G^2$ for the other trace.

The [first checker](verify.py) proves that every pair of axes admits either an ordinary contradiction or, after positive rescaling, a form
$$
 L_i=\begin{pmatrix}\alpha&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},\qquad
 \alpha=2/5,\qquad |\zeta_i|\le z=13/50.
$$
It uses the same finite cover separately in both planes. Absent an ordinary contradiction there are now **two** compatible local forms for the given geometry.

## Eliminating the other plane at fixed $f$

Write $Gf=(p,q,r)^T$, $y=f_v$ and $P=|p|,Y=|y|,R=|r|$. Put $d=xW-h^2=55-15s$ and $m=h^2-cW=5-15s$. Elimination gives
$$
 f_u=(Wp+my-hr)/d,\qquad f_w=(-hp-6hy+xr)/d,\qquad
 q=(-mp+300y+6hr)/d.
$$
Use the **other plane** $(v,w)$ first, with $H_{vw}=H_{wv}=-1$ and all other entries zero. This has $t=n_z=0$, so every axis is admitted. By (1),
$$
 4h\Re(\bar q r)\le300|f_u|^2.
$$
Expanding $|q-(6h/d)r|^2$ now bounds $|q|^2$ in terms of $P,Y,R$. With lower and upper endpoints denoted by subscripts $-,+$, put
$$
 U=\frac{W_+P+m_+Y+h_+R}{d_-},\quad
 V=\frac{h_+P+6h_+Y+x_+R}{d_-},\quad
 q_0=\frac{m_+P+300Y}{d_-}.
$$
Then $|f_u|\le U$, $|f_w|\le V$ and
$$
 |q|^2\le Q_2=q_0^2+\frac{900}{d_-}U^2-\left(\frac{6h_-}{d_+}\right)^2R^2,
 \qquad |q|\le q_0+6h_+R/d_-. \tag{2}
$$
This step uses the same $f$ as the next determinant. In particular the nonpositive last term in $Q_2$ must be retained with a lower bound on its coefficient.

For the simultaneous form use
$$
 H=\begin{pmatrix}
 \alpha+|\zeta_2|^2&-\zeta_1\bar\zeta_2&\zeta_1\\
 -\bar\zeta_1\zeta_2&\alpha+|\zeta_1|^2&\zeta_2\\
 \bar\zeta_1&\bar\zeta_2&-1
 \end{pmatrix}.
$$
With $A_0=\alpha+|\zeta_1|^2+|\zeta_2|^2$, the anchor block has eigenvalues $\alpha,A_0$. The Schur complement eliminating $j$ is $A_0 L_i/(\alpha+|\zeta_i|^2)$, so this $H$ admits all four old selections and has one negative eigenvalue. Also
$$
 \operatorname{adj} H=A_0
 \begin{pmatrix}-1&0&-\zeta_1\\0&-1&-\zeta_2\\-\bar\zeta_1&-\bar\zeta_2&\alpha\end{pmatrix}.
$$
Take $A=\alpha+2z^2$ and $B=W_- -2x_+(\alpha+z^2)-4h_+ z-2|c|_{\max}z^2$. We have $-T\ge B>0$. In (1) divide by $-T$. Bound the anchor block above by $A I$, use (2), and drop the nonnegative adjugate term in $|f_w|^2$. The result is
$$
 D_\theta=R^2-A(P^2+Q_2)-2zPR-M_\theta
  -\frac{300A}{B}\left[U^2+Y^2+2z(U+Y)V\right]\le0,
$$
where either of the following is an upper bound for $2z|q|R$,
$$
 M_0=2z(q_0+6h_+R/d_-)R,\qquad
 M_\theta=\theta Q_2+z^2R^2/\theta\quad(\theta>0).
$$

### Seven new pointwise inequalities

For each row the verifier checks the positive definiteness of the quadratic
$$
 300Y^2+kP^2-\tau R^2+\lambda D_\theta
$$
by its three leading principal minors. Since $\lambda>0$ and $D_\theta\le0$, every fifth outcome satisfies $300Y^2\ge\tau R^2-kP^2$. These bounds were obtained without dividing by any component of the fifth ray.

| $k$ | $\tau$ | $\lambda$ | $\theta$ |
|---:|---:|---:|---:|
| 2 | 3/10 | 1/2 | 0 |
| 5 | 7/10 | 6/5 | 0 |
| 10 | 6/5 | 41/20 | 0 |
| 15 | 3/2 | 5/2 | 0 |
| 20 | 17/10 | 11/4 | 3/5 |
| 30 | 19/10 | 29/10 | 3/5 |
| 50 | 2 | 59/20 | 3/5 |

## The final $(u,w)$ test and completeness

Let $N=P^2+R^2$. If $N>0$, the normalized projected vector $(p,r)/\sqrt N$ has pure Bloch vector $F$, with $F_z=(R^2-P^2)/N$. Thus
$$
 \frac{300|f_v|^2}{N}\ge
 \max\left(0,\ \max_{k,\tau}\frac{\tau-k+(\tau+k)F_z}{2},\ \max_{n,t}\frac{T_*}{\Delta}(t-n\cdot F)\right).
$$
The last terms come from (1) on $(u,w)$, for any admissible ordinary form with $T_*\le-T$ and $T_*>0$. Negative terms may be ignored. This is where the two companion-plane bounds constrain the same fifth outcome.

For each pair of old axis patches, the [sphere checker](cover.cpp) either finds an ordinary trace contradiction or proves that the displayed maximum exceeds one affine function $m_0+\ell\cdot F$ on the **entire** unit sphere, with $K=m_0I+\ell\cdot\sigma$ on $(u,w)$, extended by zero on $v$, and $\operatorname{tr}(G^2K)>300$. Summing with weights $\omega_f N$ gives
$$
 300\ge\sum_{N>0}\omega_f\,300|f_v|^2>\operatorname{tr}(G^2K)>300.
$$
Zero projections contribute nothing to the mean of $K$. At least one nonzero projection is required by completeness and invertibility of $G$. This contradicts the existence of the fifth POVM.

## Exact replay

Run `python3 -B verify.py` in this directory. Python checks the first cover, proves the seven quadratic inequalities over the closed $s$ interval with rational arithmetic and emits a temporary header for the C++17 checker. It bounds $h$ outward in millionths with integer square roots. The second checker uses the [Round 32 sphere method](../../round32/qubit/PROOF.md#standalone-replay). All floating-point suggestions, including trigonometric choices and fitted affine slopes, require integer or rational acceptance tests.

Both old-axis covers use the three positive cube faces and all six unordered pairs of faces. On each patch a fixed sign must give $\pm n\cdot x\ge t\|x\|$ at all four raw corners, which suffices throughout by convexity. Threshold zero admits every axis. The sphere cover uses all six signed faces. For an affine difference $c+e\cdot F$, if $c\le0$ test $e\cdot x>-c\|x\|$ at all four corners. If $c>0$ use the sufficient linear inequality $\|j\|e\cdot x+c\,j\cdot x>0$ there, with $j$ the sum of the raw corners. Cauchy–Schwarz extends it to every normalized point. Failure at a depth limit rejects the verification.

Affine coefficients use scale $2^{14}$. Each signed coefficient rounded down can cost at most one unit on the sphere. The checker subtracts an extra three units from the constant of ordinary rows and one for the new axial rows. The mean bound uses the adverse endpoints of both diagonal entries and the real off-diagonal coupling. With $|n_i|,t\le2048$, $\Delta\ge1$ and $T_*<27000$, affine coefficients have magnitude below $10^{12}$ in scaled units, including the tested slope correction. At fifth-face depth eight the products before squaring fit signed 64-bit integers and the squared tests fit signed 128-bit integers.

The reference replay passed 15,678 closed pairs in the first cover and 96,990 in the second. Of the latter, 77,714 used the pointwise sphere test, with the rest settled by ordinary traces. Counts may vary with the suggested directions.
