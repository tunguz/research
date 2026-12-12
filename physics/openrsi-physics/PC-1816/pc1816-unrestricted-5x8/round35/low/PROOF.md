# Near the common perpendicular with arbitrary marginal eigenvectors

Let $u$ and $v$ be the two perpendicular repeated Alice rays, with $w$ perpendicular to both. Write $G=21\rho_A=5I+5aa^*+bb^*$ for orthogonal unit eigenvectors $a,b$. The four bases through $u,v$ can have arbitrary complex companions. The fifth Alice measurement and each of any finite number of Bob measurements may be finite POVMs. The state may be mixed.

**Theorem.** If $0\le k=10-G_{ww}\le 1/4$, then a perfect quantum strategy admits a perfect classical strategy. This holds with no condition on the relative weights or phases of either eigenvector.

## Three coordinates and outward bounds

Swap $u,v$ so $d=(G_{uu}-G_{vv})/2\ge0$. Choose phases so $h=G_{uw}$ and $g=G_{vw}$ are nonnegative real, allowing either or both to be zero. Write
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\h&g&W\end{pmatrix},
 \qquad x=(11+k)/2+d,\quad y=(11+k)/2-d,\quad W=10-k.
$$
The chart uses $(h,g,d)$, with $k$ bounded on each box. For $s=1-|a_w|^2$ and $Z=|b_w|^2$, we have $k=5s-Z$ and $0\le Z\le s$, so $4Z\le k$. By the squared norm of $(G-10I)w$,
$$
 h^2+g^2=k(5-k)-4Z,\qquad k(4-k)\le h^2+g^2\le k(5-k).
$$
Thus $h^2+g^2\le19/16$ and $d\le (1+k)/2\le5/8$ since $y\ge5$. Given $v\le h^2+g^2\le V$ the increasing branches give
$$
 5/2-\sqrt{25/4-v}\le k\le 2-\sqrt{4-V}.
$$
Intersect with the theorem's interval and call the endpoints $k_0,K$. The positive semidefinite compression to $(v,w)$ of $G-5I$ implies
$$
 d\le (1+k)/2-g^2/(5-k)\le(1+K)/2-g_{\min}^2/(5-K).
$$
The last expression uses monotonicity, since $1/2-g_{\min}^2/(5-k)^2>0$ on this band.

The trace $\operatorname{tr}(G^2)=161$ gives
$$
 |c|^2=(1-k)^2/4+4Z-d^2\le(1+K)^2/4-d_{\min}^2 .
$$
Direct multiplication yields
$$
\begin{aligned}
 (G^2)_{uu}&=61/2+5k+k^2/2+4Z+(11+k)d+h^2,\\
 (G^2)_{vv}&=61/2+5k+k^2/2+4Z-(11+k)d+g^2,\\
 (G^2)_{ww}&=100-15k-4Z,\qquad (G^2)_{uv}=(11+k)c+hg,\\
 (G^2)_{uw}&=(x+W)h+cg,\qquad (G^2)_{vw}=(y+W)g+\bar c h .
\end{aligned}
$$
For instance the verifier encloses $\Re(G^2)_{uw}$ by endpoint products of $(x+W)h$ enlarged by the upper bound on $|c|g$ on both sides. The same error bounds $|\Im(G^2)_{uw}|$. The real part may be negative. In the other plane the upper endpoint $(y_{\max}+W_{\max})g_{\max}+|c|_{\max}h_{\max}$ also bounds $|(G^2)_{vw}|$ by the triangle inequality. In each plane choose the Bloch $y$ reflection, if necessary, to give the corresponding off-diagonal of $G^2$ nonnegative imaginary part for the ordinary tests and the final mean check. This reflects the forms and the projected fifth rays together. The joint bounds use only moduli and real parts or absolute imaginary parts, so both local choices can be reflected back before pairing. The lower bound $25$ on each diagonal comes from the spectrum of $G^2$.

## The local and pointwise tests

Use the [unequal-plane argument](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases). A strategy without a perfect classical strategy must satisfy its determinant condition for **every** ray $f$ of a rank-one refinement of the fifth Alice measurement. Ordinary trace witnesses already contradict the summed determinant. Failing those, the first covers supply a local form on each companion plane
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\ \bar\zeta_i&-1\end{pmatrix},
 \qquad |\zeta_i|\le Z_i.
$$
The two old axes on that plane each have a companion of nonnegative expectation. In some boxes the $v$-plane cover is performed separately on consecutive subintervals of $g$, always using the **same** $\alpha_v,Z_v$. This permits more accurate tests of the ordinary witnesses without changing any subsequent bounds.

The [support checker](../supports.py) applies the joint determinant and the opposite-plane inequality to the same $f$. The needed coefficients of the elimination are
$$
 d'=xW-h^2,\quad m=hg-Wc,\quad n=xg-\bar c h .
$$
The verifier bounds $d'$ by signed endpoints, $|m|$ by $hg+W|c|$, and $|n|$ between $\max(0,xg-|c|h)$ and $xg+|c|h$. The opposite-plane inequality $4g\Re(\overline{(Gf)_v}(Gf)_w)\le300|f_u|^2$ is automatic when $g=0$. No part of this proof divides by $h$ or $g$. The [same-outcome calculation](../../round34/moment/PROOF.md#same-outcome-bounds) therefore applies up to all boundaries, including $k=0$. It certifies
$$
 300 |f_v|^2 \ge \tau |(Gf)_w|^2-\kappa |(Gf)_u|^2
$$
by positive definiteness of rational quadratic forms. The final $u$-plane cover combines these bounds with the ordinary rows before summing by fifth-measurement completeness.

## Additional joint trace witnesses

The [trace generator](traces.py) provides an additional way to close a pair of $u$-plane axis patches. Keep the guaranteed $v$-plane cap $\beta=\alpha_v$, $|\zeta_v|\le z=Z_v$. In the $u$ plane a different local form can be used for this test. Write its positive diagonal as $\alpha$, its off-diagonal as $\zeta=\xi+\mathrm i\eta$ and let $r\ge |\zeta|$. Put $e=r^2/\alpha$ and $f_0=z^2/\beta$.

For $M=G,G^2$, use upper bounds $X,Y$ on the $uu,vv$ entries and a lower bound $W_0$ on the $ww$ entry. Use upper bounds $b,c_0,\epsilon$ on $|M_{vw}|, |M_{uv}|, |\Im M_{uw}|$ and $j_-,j_+$ enclosing $\Re M_{uw}$. The [joint matrix](../../round34/moment/PROOF.md#coupling-the-two-forms) then obeys
$$
 -\operatorname{tr}(MH)\ge
 B_M=W_0-2bz-X(1+f_0)\alpha-Y\beta(1+e)
     -2c_0rz-2\xi j_{\mathrm{end}}-2\epsilon|\eta|,
$$
where $j_{\mathrm{end}}$ maximizes $\xi j_{\mathrm{end}}$. The cost $-\sigma_2(H)$ is at most $(1+e+f_0)(\alpha+\beta-\alpha\beta)$. Thus $B_G,B_{G^2}>0$ and
$$
 B_G B_{G^2}>300(1+e+f_0)(\alpha+\beta-\alpha\beta)
$$
give an ordinary summed contradiction for any compatible choice on the other plane. These tests can use any $u$-plane form satisfying the axis conditions, even if it falls outside the $u$-plane cap used for the pointwise supports.

For direction $(n_x,n_y,-N)$ and threshold $0\le t<N$, the proposed form has $\alpha=(N-t)/(N+t)$ and $\zeta=(n_x+\mathrm i n_y)/(N+t)$. The code rounds $\sqrt{n_x^2+n_y^2}$ up in millionths by integer square root before dividing by $N+t$. Floating-point bisection only proposes $t$. Exact rational inequalities are required before adding either sign of $n_y$ to the trace list. The [sphere checker](../cover.cpp) requires a common row for the whole pair of closed axis patches. All components and thresholds of extra rows are bounded by $10^6$, giving dot products below $7\cdot10^9$ in magnitude at axis depth 11. Squared comparisons use signed 128-bit integers. The [Round 34 sphere proof](../../round34/moment/PROOF.md#final-sphere-cover-and-replay) applies without a sign condition on $j_-$.

## Exact replay

Run `python3 -B round35/low/verify.py` from the project directory. The [driver](verify.py) requires only the Python standard library and a C++17 compiler supporting signed 128-bit arithmetic. Use `CXX` to select the compiler and `JOBS` to set the number of workers.

Each row of [cells.txt](cells.txt) starts with the lower and upper endpoints for $h,g,d$ in that order, in thousandths. The next four integers are $\alpha_u,Z_u,\alpha_v,Z_v$ in hundredths. The last integer specifies the number of subintervals for the $v$-plane local test. The subdivision starts and ends at the given endpoints. An empty subinterval box is skipped only if its lower bound on $h^2+g^2$ exceeds $19/16$ or the proved upper bound on $d$ is below the lower endpoint.

The driver adds $0$ and $1090$ to the set of all coupling endpoints in thousandths. This spans both axes since $1.09^2>19/16$. For every product of consecutive closed intervals whose lower corner has squared length at most $19/16$, it collects the rows containing the entire rectangle and checks their $d$ intervals cover $[0,5/8]$. Every geometric patch is closed, including all endpoints. Square roots are rounded outward by integer arithmetic in millionths, and the inputs to the integer covers are also rounded outward in millionths. Only the direction proposals and the affine fit use floating point.
