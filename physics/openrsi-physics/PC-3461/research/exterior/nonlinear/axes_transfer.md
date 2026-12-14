# A bounded-mode matching obstruction at the order-one seed

This is a linear test motivated by the nonlinear boundary value calculation. At the order-one equal-spin extremal Kerr–AdS₅ seed, allowing bounded fractional radial powers in the canonical linear system **still cannot match** an infinitesimal degree-four horizon deformation to a smooth normalizable end. This strengthens the [smooth matching obstruction](../response.md) in one channel. It says nothing directly about isolated finite-amplitude exteriors.

Run **python3 -B axes_transfer.py** with SymPy and python-flint, leaving assertions enabled. The [checker](axes_transfer.py) uses rational identities and Arb interval arithmetic. It does not sample or truncate the allowed exponents. The proof below specifies the hypotheses needed to apply this to gravity.

## End conditions and scope

Use the [stationary biaxial reduction](../matching.md) on the punctured exterior, with a first variation at the equal-spin background $s=7/5$. Keep Legendre degree $\ell=4$ only, so $L=20$. The result uses the 18-component system of [the exact response](../response.md#compact-radial-system), with radial coordinate $t=(x-s)/(x-s+1+3s)$, matrices $Y,P$, and $\dot{}=t(1-t)\partial_t$. In this note $t$ denotes a radial coordinate, not time.

**Precise statement.** The only solution of that necessary system satisfying both of the following is zero.

1. $Y,P$ stay bounded as $t\downarrow0$.
2. $Y,P$ extend $C^3$ in $z=1-t$ to $z=0$ with value zero.

There are no imposed symmetry or trace relations on the matrix unknowns in this test. The extra nonphysical degrees of freedom make the exclusion stronger. In particular it applies to a nonzero horizon amplitude, since $Y_{22}(0)=-2\alpha$ in the regular normalization. The smooth-horizon bounds in [matching §3](../matching.md#3-smoothness-at-the-degenerate-horizon) suffice at the first end. Positive fractional powers and bounded logarithmic derivatives in that regular frame are allowed. Boundedness of arbitrary raw coordinate components by itself does not imply this hypothesis.

For the outer condition one sufficient assumption is a fixed round Fefferman–Graham end, with the variation of the physical tangential metric $O(x^{-1})$ and smooth in $1/x$ after factoring this decay. Use a common radial gauge with unchanged radial block. Only the selected angular channel matters. The argument also works for expansions of finite order with enough derivatives to give the stated $C^3$ extension.

To check the sufficient assumption, first work in that outer chart. The angular connection variation is $O(x^{-2})$, and its radial component vanishes. The radial derivative of the twist potential variation is $O(x^{-2})$ using $dw=D\lambda *_{g_3}dA$. Indeed $D\lambda=O(x^3)$, the star on sphere two-forms costs $O(x^{-3})$, and the relative metric variations are $O(x^{-2})$. The radial integral is bounded and smooth in $1/x$. The [polar gauge change](../matching.md#2-background-and-harmonic-gauge) has $u=O(x^{-2})$, $v=O(1)$ since the mixed radial-angular term vanishes initially and $v=-Bu'$. In the new gauge
$$
 \delta w=O(1),\qquad
 \lambda^{-1}\delta\lambda=(v/x)I+O(x^{-2}).
$$
Using the Schur identities of [matching §5](../matching.md#5-fixed-conformal-boundary) gives $X_{i3}=O(x^{-3})$ for $i=1,2$, $X_{33}=O(x^{-1})$ and $X_{1:2,1:2}=(v/x)I+O(x^{-2})$. Also $X_{3j}=w^tX_{1:2,j}-\delta w_j+w_j\delta\log D=O(1)$ for $j=1,2$. The fixed lower triangular part of the regular frame preserves the needed upper-triangular orders. Conjugation by $\operatorname{diag}(y,1,1/y)$ with $y=x-s$ now gives $Y=O(x^{-1})$ entrywise. All operations preserve expansions in $1/x$. The first equation gives the same bound for $P$.

## The two local solution spaces

Write $v$ for the vector stacking the rows of $Y$ followed by the rows of $P$, after the **same** constant conjugation of both matrices by $\operatorname{diag}(1/32,1,1/4)$. This improves the arithmetic conditioning. At either end the system in the local variable $u$ is
$$
 u(1-u)v'=(A_0+uA_1+u^2A_2)v.
$$
At the horizon $u=t$. At infinity $u=1-t$, so the matrix is evaluated at $1-u$ and negated. The checker takes the Jacobian of the displayed linear system from [response.py](../response.py). It verifies the exact quadratic dependence, with rational coefficients.

A series $u^p\sum_{j\ge0}v_j u^j$ must satisfy $(pI-A_0)v_0=0$ and, for $j\ge1$,
$$
 ((p+j)I-A_0)v_j=((p+j-1)I+A_1)v_{j-1}+A_2 v_{j-2},
 \qquad v_{-1}=0.
 \tag{1}
$$

**Horizon.** Set $b=p(p+1)$, $c=1+3s$. The characteristic polynomial is
$$
 \frac{b(cb-L)^2 A(b)B(b)^2}{c^8},
\quad
 \begin{aligned}
 A(b)&=c^2b^2-(132s^2+122s+26)b+388s^2+436s+120,\\
 B(b)&=c^2b^2-(78s^2+68s+14)b+100s^2+100s+24 .
 \end{aligned}
$$
The checker verifies that $b(cb-L)A(b)B(b)$ annihilates $A_0$ as a polynomial in $p$. Its roots are distinct real numbers, with six nonnegative values and their reflections $-1-p$. The nonnegative ones are

| $p$ approximately | Multiplicity | Zero-based columns used in the projector |
|---:|---:|:---|
| 0 | 1 | 6 |
| 0.880890881 | 2 | 6, 3 |
| 1.523895710 | 2 | 3, 8 |
| 1.667170966 | 1 | 6 |
| 2.378445426 | 2 | 3, 5 |
| 3.056616911 | 1 | 4 |

No two nonnegative roots differ by a positive integer. The code verifies separation and nonresonance with real balls. For each such $p$ it chooses the listed columns of the exact spectral projector
$$
 \prod_{\lambda\ne p}\frac{A_0-\lambda I}{p-\lambda}
$$
over all distinct roots, including the negative ones. Equation (1) determines the corresponding columns at all higher orders. The determinant below checks their independence. The additional exponent $1.523895710\ldots$ and some repeated directions arise because the enlarged system does not impose physical matrix constraints.

For completeness the bounded solution space has dimension **at most nine** even without assuming any series at the horizon. Diagonalize $A_0$ and let $l=\log u$. Then $dv/dl=(A_0+O(e^l))v$ in an eigenbasis. At a sufficiently negative $l_0$, projection on the nine nonnegative eigendirections is injective on bounded solutions. Indeed suppose this projection vanishes there. Integrate the nonnegative components backwards from $l_0$ and the negative components forwards from $-\infty$, using variation of constants. The homogeneous propagators have norm at most one in the respective directions. The negative components have zero initial term in the limit by boundedness. Thus the supremum norm on $(-\infty,l_0]$ is bounded by itself times $C e^{l_0}<1$. The solution vanishes. This also rules out hidden bounded logarithmic or flat modes beyond the nine columns.

**Infinity.** Here the checker gives the characteristic polynomial
$$
 (p+1)p^4(p-1)^8(p-2)^4(p-3).
$$
Use $p=0$, $v_0=0$ in (1). The three equations at orders 1, 2, 3 form a rational $54\times54$ linear system on $(v_1,v_2,v_3)$. Its nullspace has dimension nine. The code computes a basis exactly. All orders $j\ge4$ are uniquely determined.

These nine analytic series exhaust the stated $C^3$ solutions. A $C^3$ solution must obey the three Taylor equations. Subtract the convergent series with those coefficients. The remainder is $o(u^3)$. After dividing the remainder by $u^3$, the system in $\log u$ has constant matrix $A_0-3I$ plus $O(u)$. Its forward constant propagator is bounded since the only eigenvalue at zero is simple and all others have negative real part. Integrate from $-\infty$ using the zero limit. The same supremum bound as above forces this divided remainder to vanish.

## Midpoint certificate and tails

For either end set $w_j=2^{-j}v_j$. The checker verifies the matrix infinity norms of $(A_0,A_1,A_2)$ are bounded by $(12,14,4)$. For $h=p+j$ and $j>156$ the Neumann bound applied to (1) yields
$$
 \|w_j\|_\infty\le
 \frac{(h-1+14)/2+4/4}{h-12}
 \max(\|w_{j-1}\|_\infty,\|w_{j-2}\|_\infty)
 \le\frac23\max(\|w_{j-1}\|_\infty,\|w_{j-2}\|_\infty).
$$
This applies to each column separately. Thus the series converge in a neighborhood of $u=1/2$. Grouping consecutive pairs, the whole tail after order 156 is bounded by four times the larger of the last two coefficient norms. At the horizon omit the nonzero common column factor $2^{-p}$ at this midpoint. Every entry of the two resulting midpoint matrices is enclosed by 384-bit Arb arithmetic, with an explicit tail ball added. The maximum tail radius in the run was below $10^{-39}$.

Concatenating the nine horizon columns with the nine infinity columns gives an $18\times18$ matrix. With the chosen column normalizations, the interval determinant is contained in
$$
 (0.07874740082953,\ 0.07874740082955).
$$
Only its separation from zero is intrinsic. The two solution spaces have zero intersection at the midpoint, proving the claimed obstruction by ordinary uniqueness on the open interval.

There is a quantitative version in this particular balanced frame. Let $T$ denote the concatenated midpoint matrix, and $a=-Y_{22}(0)/2$ the horizon amplitude of its first column. All eight other horizon columns decay at $t=0$. For any bounded horizon solution $v_H$ of amplitude $\alpha$ and any smooth decaying outer solution $v_O$, the first row of $T^{-1}$ acting on their midpoint difference therefore gives $\alpha/a$. The checker encloses $|a|\sum_j|(T^{-1})_{1j}|<0.56723$. In these coordinates this implies
$$
 \|v_H(1/2)-v_O(1/2)\|_\infty \ge 1.7629\,|\alpha| .
$$
The norm compares the balanced $Y,P$ variables, including momentum. It is neither a physical invariant nor a bound on a nonlinear junction residual in another gauge.

This test concerns the stationary linearized problem around the order-one homogeneous seed. For example, a numerical family with fixed round boundary could evade this argument if its parameter derivative becomes unbounded in the canonical variables near the horizon. The computation gives no direct nonexistence theorem for the individual finite-amplitude profiles.
