# A comparison proof for the negative transport sweeps

[Arithmetic and constraint recovery](bounds.hpp) · [Derivative and transport](kernel.hpp) · [Strip tests](integrate.cpp) · [Plans and scheduling](run.py) · [Independent arithmetic controls](tests.md)

**Claim.** Given the [continuous proposal ranges](ranges.md), [continuous defect, launch and jump bounds](defects.md) for the same proposals and the incoming hypotheses specified below, a successful run bounds the constrained evolution everywhere on the specified closed strips. Its terminal arrays bound the whole last slab. All assertions apply to every real phase in the corresponding tile. Here is a proof directly for the operations in these files.

The comparison starts at each prescribed launch. The [moving section](section.md) determines the errors for a physical restart. The [early RT edge](early.md) has a separate comparison. The strip calculation alone does not place a physical orbit in the launch budgets or prove dispersion outside its last incoming ray.

## 1. Evolution in a fixed chart

Take the launch radius as unit, write $\tau$ for elapsed label time, and set
$$
 a=e^{-\tau},\qquad v=1-a(1-y),\qquad
 D=\partial_\tau+(y-1)\partial_y,\qquad
 A_j f(y)=\int_0^1 x^j f(xy)\,dx.
$$
The operator $D$ holds the original incoming label $v$ fixed. In state variables $Z,M$ the radial constraints, in evaluation order, are
$$
\begin{aligned}
 L&=\exp Z,\quad C=L(0),\quad K=A_0 L,\quad R=yK,\\
 W&=M/L,\quad U=W/L,\quad Y=A_0 W/K,\quad N=A_1(KW)/K^2,\\
 G&=\exp(2y^2 A_1(KLN^2)),\qquad b=A_0(LG)/K,\\
 J&=2A_2(K^2LGN^2)/K^3,\quad d=RJ,\quad F=2RGN^3-3dN .
\end{aligned}
$$
The transport equations and physical quantities used here are
$$
 (DZ,DM+M)=\mathcal S=(-Cd,CL^2F),\quad
 r=aR,\quad q=RN,\quad Q=RU,\quad \kappa=G/b-1=Rd/b .
$$
Indeed $R_y=L$, $(R^2N)_y=RW$, $G_y=2RLGN^2$ and $(Rb)_y=LG$. Integration of $(RG-Rb)_y=2R^2LGN^2$ gives $G-b=Rd$ including the axis by continuity. The wave satisfies $h_y=W$ and $h-\psi=RN$, hence $rh_r=RU$. See the [regular coordinate derivation](../../paper/stage4_transfer/regularity.tex) for the reconstruction in physical time.

For existence on the intervals used here, the moments have operator norms at most $1/(j+1)$ on continuous functions. The formulas define a smooth map of $(Z,M)$ with bounded derivatives on each sup norm ball, since $L,K$ have uniform positive lower bounds there. Integrate backwards to the launch or a previous face along $y(u)=1-(1-y)e^{u-\tau}$ for $u\le\tau$, with propagators $1,e^{u-\tau}$. This integral map contracts on a sufficiently short time interval in a bounded ball containing the free evolution with room to spare. The length can be chosen from the state bound alone. Thus bounded sup norm permits continuation through a finite endpoint. The same local argument works in each radial $C^k$ norm since $\partial_y^k A_j f=A_{j+k}\partial_y^k f$ and the foot map has slope at most one. The highest derivatives enter source estimates at most linearly once lower derivatives are bounded. Grönwall and induction propagate smooth initial data, with time derivatives given by the equations. Differentiating the contraction in its data gives the linearized flow, extended through any such compact interval by successive local solutions. No estimate on a derivative of the numerical residual is used.

## 2. Recovering the constraints

Write the seven proposed fields as $(l,m,w,k,n,g,d_p)$ and $c=l(0)$. Let $e_0,\ldots,e_6$ bound the absolute values of
$$
\begin{aligned}
 &k-A_0l,\quad lw-m,\quad k^2n-A_1(kw),\\
 &g-1-2y^2 A_1(kl n^2g),\quad k^2d_p-2yA_2(k^2lg n^2),\\
 &Dl+cld_p,\quad (D+1)m-cl^2(2ykgn^3-3d_p n).
\end{aligned}
$$
Consider all states within $\eta$ of $(\log l,m)$ in both sup norms. Below, absolute differences are bounded by $\Delta$ quantities. Products of positive bounds use upper endpoints, positive denominators use lower endpoints and signed expressions use interval ranges. For $0\le x<1$ write $\beta(x)=x/(1-x)\ge e^x-1$. The program checks this domain and the needed positivity.

Since $A_0l\le k+e_0$, the exponential displacement can be bounded before integration. Subtracting $Lw$ from $M$ and comparing the $K^2N$ primitives next gives
$$
\begin{aligned}
 \Delta L&=l\beta(\eta), & \Delta K&=e_0+(k+e_0)\beta(\eta),\\
 \Delta W&=(e_1+\eta+|w|\Delta L)/L,&
 \Delta_2&=(K+k)\Delta K,\\
 \Delta N&=\{A_1(K\Delta W+|w|\Delta K)+e_2+|n|\Delta_2\}/K^2 .
\end{aligned}
$$
Intersect the enlarged $w$ range with $(m+[-\eta,\eta])/L$.

To control $G$ from the integrated defect, set $Tf(y)=\int_0^y 2xkln^2 f\,dx$ and $g_0=\exp(2y^2 A_1(kln^2))$. Since $k,l>0$, $T$ is positive. Its $j$-th power has norm at most $\|2xkln^2\|_\infty^j/j!$ by integration over a simplex. Thus $(I-T)^{-1}$ is positive and sends $1$ to $g_0$. Applying it to the defect gives $|g-g_0|\le e_3 g_0$, so $g_0\le g/(1-e_3)$ with $e_3<1$. Telescope the exponent difference and the integrand of $K^2d$ to obtain
$$
\begin{aligned}
 \lambda&=2y^2 A_1\big((K\Delta L+l\Delta K)N^2+kl|N+n|\Delta N\big),\\
 \Delta G&=g\{\beta(\lambda)+e_3\}/(1-e_3),\\
 P_\Delta&=(\Delta_2 L+k^2\Delta L)GN^2+
             k^2l(\Delta G\,N^2+g|N+n|\Delta N),\\
 \Delta d&=\{2yA_2(P_\Delta)+e_4+|d_p|\Delta_2\}/K^2 .
\end{aligned}
$$
The enlarged proposal interval for $d$ intersects the direct interval $RJ\ge0$, and the $J$ interval can be intersected with $d/R$ away from the first cell. Intersect the primitive for $b$ with $G-Rd$. All intersections must succeed.

For $p=1,2,3$, `Moment<p>` includes the whole spatial cell in $A_{p-1}$. In grid units let $S_i$ enclose the unnormalized primitive to index $i$, starting at zero. For integrand interval $I_i$ the update is
$$
 S_{i+1}=S_i+\big((i+1)^p-i^p\big)I_i/p .
$$
For $i>0$ the normalized value at $u\in[i,i+1]$ belongs to $(i/u)^p S_i/i^p+(1-(i/u)^p)I_i/p$. Its range is in the hull of the two normalized endpoint intervals, since the mixing weight runs monotonically between the two endpoint weights. The first cell uses $I_0/p$ throughout. Thus even signed integrands require no division by an interval containing zero.

Use this recovery twice. At $\eta=0$ the constrained primary fields equal $l,m$. The exact difference $F-(2ykgn^3-3d_pn)$ is
$$
 [2RG(N^2+Nn+n^2)-3d]\,(N-n)
 +2yn^3\{G(K-k)+k(G-g)\}-3n(d-d_p).
$$
Take the absolute value of the first coefficient **after** its subtraction, then apply the preceding bounds to obtain $\Delta F$. The source error for the proposed primary fields is bounded by
$$
 f=(e_5/l+c\Delta d,\ e_6+cl^2\Delta F).
$$
The second recovery uses the full guard to bound the derivative of the constrained source and the physical observables.

## 3. A signed derivative on the whole guard

Let $(z,u)=(\delta Z,\delta M)$. A row at $(y,s)$ acts against $(z(s),u(s))$ by integration over $0\le s\le y$. Write $r_s=(L(s),0)$ for the row of $\delta R$ and $\rho=R(s)/R(y)$ for $y>0$. Unmarked fields are evaluated at $y$. Vary $R^2 N=\int_0^y RW\,dx$ with $\delta W=u/L-Wz$. Interchanging the integrals in $\int W\delta R$ contributes the factor $\int_s^y W=R(y)Y(y)-R(s)Y(s)$. After division by $R(y)$ the row of $R\delta N$ is
$$
 V=\big((Y-2N-\rho(Y(s)+U(s)))L(s),\ \rho/L(s)\big).
$$

Put $\sigma=\delta\log G-2RN^2\delta R$. The identities $RN_y=L(U-2N)$ and $R_y=L$ cancel the $\delta L$ terms and give
$$
 \sigma_y=4LN\{R\delta N-(U-2N)\delta R\}.
$$
The rows of $\sigma_y,\sigma,R^{-2}\int_0^y Rb\,\sigma_y\,dx$ are therefore
$$
 A=4LN\{V-(U-2N)r_s\},\quad
 H=\int_s^y A(x,s)\,dx,\quad
 B=\frac{\int_s^y A(x,s)R(x)b(x)\,dx}{R(y)^2}.
$$
In the first coordinate of $A$ the two $2N$ terms cancel exactly. Integrating $\delta(LG)=LG\sigma+(G\delta R)_y$ by parts gives
$$
 \delta(Rb)=Rb\,\sigma-\int_0^y Rb\,\sigma_y\,dx+G\delta R .
$$
Substitute into $d=(G-b)/R$ and then $F=2RGN^3-3dN$. With $P=GN^2$ the rows of $\delta d,\delta F$ are
$$
\begin{aligned}
 D_*&=dH+B+2(P-J)r_s,\\
 F_*&=(6P-3J)V+FH-3NB+
       \{2NP(1+2R^2N^2)-6N(P-J)\}r_s .
\end{aligned}
$$
Thus $\delta\mathcal S$ has integral rows $-CD_*,CL^2F_*$ and the extra point terms
$$
 -Cd\,z(0),\qquad CL^2 F\{z(0)+2z(y)\}.
$$
At $y=0$ both sources vanish identically.

Here is how `jacobian` obtains a nonnegative matrix $\mathcal D$ of two-by-two blocks. For a fixed source $s$ in cell $j$, advance the target cell $i\ge j$. Use $\rho\in[0,1]$ from $L>0$, tightening by interval division off cell zero. Each signed history accumulates the integrals of $A$ and $ARb$ up to the next left face. On the diagonal the interval from $s$ to the current point or right face costs the hull of zero and the cell integrand times the full width $\Delta$. Store this partial contribution once. Farther out, add the same kind of partial term for evaluation but store the full increment for the next history. This covers every intermediate endpoint even when $s$ lies on a grid face. In cell zero the weighted quotient uses
$$
 B=\int_s^y\frac{x}{y^2}\frac{A(x,s)K(x)b(x)}{K(y)^2}\,dx,\qquad
 0\le \int_s^y x/y^2\,dx\le1/2 .
$$
This explains the half factor and the hull with zero there.

Take componentwise magnitudes of the assembled signed rows and multiply by $\Delta$, including for $j=i$ where the source interval may be shorter. Add both point charges to columns $0,i$ without any width factor, accumulating both when $i=0$. Blocks above the diagonal vanish. Integrating the derivative along a straight segment of states in the guard now bounds each source difference by $\mathcal D$ applied to the cellwise sup errors.

## 4. A closed-strip supersolution

For $n$ spatial cells keep $o=4n$ closed bins of the original label $v$. The elapsed attenuation $a$ starts at one and is multiplied by an interval for $e^{-h}$ on each strip of length $h$. In cell $i$, the foot $1-(1-y)a$ increases with both $\tau$ and $y$. Evaluate the lower-left and upper-right corners outward to get $[\alpha,\omega]$. Every incident bin belongs to
$$
 B_i=\{\max(0,\lceil o\alpha\rceil-1),\ldots,\min(o-1,\lfloor o\omega\rfloor)\}.
$$
Both adjacent bins are used at a knot. The original label persists through all strips, including from the prefix into its suffix. A characteristic that has left through the axis cannot return.

At the first strip of each slab add the seam cost to each incoming pair. For density and momentum jumps bounded by $e_7,e_8$ this is
$$
 (e_7/(l_*-e_7),e_8)
$$
where $l_*>e_7$ bounds the new density below over all cells. Both traces have density at least $l_*-e_7$, so the log bound follows by the mean value theorem. The old and new comparisons each include their closed face. The actual solution has no jump. Separate launch data and extra scalar charges are specified below.

Write $a_b$ for the post-jump error pair on every surviving ray in bin $b$. For a frozen nonnegative array $T$ compute componentwise
$$
 G_b(T)=\max_{i:b\in B_i}\{f_i+(\mathcal D T)_i\},\qquad
 E_i(T)=\max_{b\in B_i}a_b+h_+\max_{b\in B_i}G_b(T),
$$
with empty maxima zero and $h_+\ge h$. The certificate requires $E_i(T)\le T_i$ simultaneously for all cells and both coordinates. A trial update needs no accuracy claim. Every update triggers a new calculation of **all** rates before the next inclusion test. The accepted error is $E_i$, and both coordinates of the applicable combined error must be strictly less than the guard.

To prove inclusion, the incoming errors already lie strictly inside. Until the first guard contact let $d_+(t)$ be the largest positive excess of either absolute error over $T_i$ at time $t$ within the strip, maximizing on the closed cells. It is continuous by compactness. For a ray ending in cell $i$ and bin $b$, every earlier cell along that ray contributed to $G_b$. Hence the source bound there is $G_b+\|\mathcal D\|_\infty d_+(t)$ using the maximum scalar row sum. Integrate with the two propagators of §1. Since both are at most one and $E_i\le T_i$,
$$
 d_+(t)\le\|\mathcal D\|_\infty\int_0^t d_+(u)\,du .
$$
Grönwall forces zero excess. Substituting back yields the sharper $E_i$, excluding contact even when $T_i$ itself exceeds the guard. A prior finite end of existence is excluded by §1. For the right face, retaining damping with $a_-\le e^{-h}\le a_+$ gives the valid outgoing pairs
$$
 a'_{Z,b}=a_{Z,b}+h_+G_{Z,b},\qquad
 a'_{M,b}=a_+a_{M,b}+(1-a_-)G_{M,b}.
$$
Only these origin bounds advance. For every column the binary `.end` file stores the overall peak pair followed by the componentwise maxima **per spatial cell over every strip of the terminal slab**.

## 5. Columns, scaling and launches

If the incoming errors and sources are dominated by nonnegative combinations of column data with coefficients $\alpha_j$ fixed along the path, take $T=\sum_j\alpha_j T^j$. The maxima above are subadditive and positively homogeneous. Consequently the combined rates, strip errors and outgoing pairs are bounded by the corresponding sums. This proves the guard test on $\sum_j\alpha_j E_i^j$ and propagation of the separate responses by induction. To compare two exact solutions with the same matrix one can use the homogeneous column, provided **both** solutions and their connecting segment lie in the guard. A translated comparison must reserve the displacement from the reference in addition to its own error.

One further scaling applies to the nominal force. Suppose all seven defects and both jumps are bounded by $\alpha$ times the charged prices, $0\le\alpha\le1$. Keep the full coefficient intervals and lower denominators. At radius zero the successive bounds through $\Delta N$ and $\lambda$ scale by at most $\alpha$. Then $\beta(\alpha x)\le\alpha\beta(x)$ and $1-\alpha e_3\ge1-e_3$ give the same conclusion for $\Delta G$. Every remaining summand in $\Delta d,\Delta F,f$ contains a scaled error factor. The jump estimate obeys $\alpha e_7/(l_*-\alpha e_7)\le\alpha e_7/(l_*-e_7)$. This uses the common full ranges throughout, including for the signed cubic coefficient. Thus a full forcing response can be multiplied by $\alpha$, including at zero.

Let $q_w$ be the supplied positive polygonal weight with 129 values in units of $10^{-4}$. Every knot lies on the origin grid, so `polygon` takes the exact maximum on each bin by the two endpoints. A weighted discrepancy of size $h_0$ means initial momentum error at most $h_0 q_w$ and zero log error. The polygon and the initial profile comparisons are inputs.

* **Predecessor** (`pred`). For $|t|\le T=3.63\cdot10^{-6}$ and $\delta=2\cdot10^{-25}$, [the stencil calculation](defects.md) supplies the full charges $(T^2+\delta)(b_0/\delta+b_1/(8\cdot10^{-13})+b_*)$. Since $8\cdot10^{-13}|t|\le t^2+\delta$, the first column has coefficient $(t^2+\delta)/(T^2+\delta)$. The second starts at $(0,q_w)$ with coefficient $h_0\le10^{-11}$. The polynomial launch is charged in the first jump.
* **Signed cut** (`cut`). Set $\theta=|t|/.0003624\in[0,1]$. The two launch pairs from the defect calculation have coefficients $1,\theta$. The first pays the ordinary rates and jumps, the second the additional momentum rate and jump $e_9,e_{10}$. The third is the weighted input column with $h_0\le10^{-11}$. The divided launch and direct extra momentum charges already include the normalization to $\theta$.
* **Central cut** (`base`). Use the zero phase, the ordinary launch and charges and the homogeneous column tested through $8.2\cdot10^{-38}$. A third response starts at zero with uniform rate $(1,1)$ and coefficient zero for the direct guard. Reuse at a positive coefficient requires a separate guard test.
* **Late paths** (`prefix`, `suffix`). For each of 14 closed groups with right endpoint $x$, the prefix starts with weighted discrepancy at most $6\cdot10^{-12}(1+x+x^2)$. The first jump compares the prescribed reflected template to the prefix proposal. At $\tau=120/500$ the binary restart passes the elapsed attenuation and all 2048 right-face origin pairs to each of the eight group subdivisions. The suffix entry jump uses the phase-matched prefix polynomial. A common prefix enclosure covers every such phase. There is no physical reset at this seam.

## 6. The three corrected stencil passes

Write $P(t)=\sum_{i=0}^4 t^iP_i$ for the seven-field stencil, and append the axis value of $l$ as an eighth field in all product estimates. Let $B$ be the exact central solution and $V$ its true variation. Assume unit initial density, zero initial density variation and launch momentum discrepancies from the designated constant and linear wave profiles bounded by $2\cdot10^{-39}$ and $105(1.85\cdot10^{-17})q_w$ respectively. Put $D_0=B-P_0$ and $D_1=V-P_1$. Each pass has its own comparison.

1. **`zero`** uses the central ranges, constant charges, and the first launch bound. After each strip, repeat constraint recovery at the achieved maximum state error. Take maxima over the slab, including the axis density error from cell zero. This bounds all eight components of $D_0$ on that slab.
2. **`first`** widens the central ranges by these bounds so that they contain $B$. Use the second launch bound and the original first-order jumps. For the first-order residual prices add the changes in the unsigned product bounds described below. The linear comparison yields the eight bounds for $D_1$ by the same strip recovery.
3. **`small`** uses $\widetilde P(t)=P(t)+D_0+tD_1$ on $|t|\le A=3.63\cdot10^{-14}$. Its launch is compared with the exact constant and linear profiles plus the prescribed quadratic term. The residuals and jumps vanish through order one since $B,V$ solve the equations and their linearization with continuous traces. For each field the central range is widened by the $D_0$ bound plus the absolute masses of orders 1 through 4 evaluated at $A$, adding the $D_1$ bound to the linear mass. The first response scales by $t^2/A^2$ and the weighted response is tested through $10^{-11}$.

For the price changes, let $p$ be the eight nonnegative mass series from [the defect proof](defects.md). Its seven unsigned product polynomials $\mathcal P(p)$ are exactly `unsigned` in the driver. With $d_i$ the bounds for $|D_i|$, the second pass adds
$$
 [t^1]\{\mathcal P(p+d_0)-\mathcal P(p)\}
$$
to the linear residual prices. The third uses $A^2b_*$ plus
$$
 \sum_{j=2}^{32} A^j[t^j]\{\mathcal P(p+d_0+td_1)-\mathcal P(p)\}.
$$
These subtractions use exact rationals. Expanding leaves precisely monomials containing a correction, all with nonnegative coefficients. Thus even upward-rounded masses majorize the signed changes. Corrections enter the integrated equations inside the moments. Linear terms, including time and space derivatives, are unchanged in the orders being priced. Jumps of these orders are unchanged as well. The third bound admits the claimed quadratic multiplier since $|t|^j\le(t^2/A^2)A^j$ for $j\ge2$ and $A\le T$.

For clarity, the variables in the second pass are $((V_L-P_{1,L})/B_L,V_M-P_{1,M})$. Differentiating $1/B_L$ cancels the term $-Cd\,\delta L$ in the linearized density equation. The resulting source derivative is precisely §3 evaluated at $B$, and the linear density defect is divided by $B_L$. The additive density jump divided by the continuous $B_L$ is covered by the log-jump bound. Enlarging the central intervals to contain $B$ suffices for every coefficient, including both copies in each product difference and both ranges of every intersection.

More explicitly, for state error $\eta$ the linearized constraint error bounds start with $B_L\eta$, $e_0+B_K\eta$ and $(e_1+\eta+|B_W|\Delta L)/B_L$. The factors in the $N$ quotient use $2B_K$ in place of $K+k$. The lapse error solves
$$
 u(y)=\xi(y)+\int_0^y(a_B u+B_G\,\delta a_B)\,dx,\qquad
 a_B=2xB_KB_L B_N^2,\qquad |\xi|\le e_3 .
$$
The positive inverse bounds the first contribution by $e_3 B_G$, and substitution gives $B_G\int_0^y\delta a_B\,dx$ for the second. The bounds in §2 dominate these because $\beta(x)\ge x$ and $1/(1-e_3)\ge1$. The product rule for $d,F$ uses the same bounds with both factors fixed at the base, including the signed coefficient $6RGN^2-3d$ on the variation of $N$. Hence both the nominal force and the achieved field errors in this pass are valid for the linear system. The guard constrains the **error** of the variation. It places no smallness requirement on $P_1$ itself.

## 7. Arithmetic and scope of a successful run

Run `python3 -B -S review/negative-independent/run.py` from the checkout root after generating fresh ranges and defects. Use a new output directory. The default schedule uses 1024 spatial cells and 16 strips per slab of length $2/500$ for the six initial comparisons, then 512 cells and two strips per $1/500$ prefix slab or four per $4/500$ suffix slab. The driver orders the three dependent passes and completes every prefix before launching suffixes. All 132 comparisons must succeed.

The guard is the upward binary64 enclosure of $10^{-9}$ for the initial comparisons except `base`, which uses $1.1\cdot10^{-9}$. Late slabs use the maximum of $2^{-33}$ and twice the largest incoming error before charging that slab's seam. The strict test is on the actual accepted arrays after all charges. A binary64 upper bound strictly below the least binary64 number greater than or equal to a rational threshold is strictly below the rational threshold itself. Thus the fixed tests suffice for the exact decimals. The code also bounds the physical edge ranges, all-radius $|Q|$ and regularity quantities on every strip. A linear auxiliary pass supplies derivative information at the base. Its observables refer to the base solution.

The arithmetic premises are correct execution of the stated C++20 build with rounding-mode support, disabled contraction and unsafe reassociation disabled, little-endian IEEE binary64, gradual underflow and correct directed elementary operations. Python compares every converted nonnegative plan entry to its exact rational and moves up one representable value if necessary, then checks the result. Binary input and output preserve the dyadic endpoints.

* `environment` sets rounding toward positive infinity and exercises signs, division and subnormals. Invalid operations, division by zero, overflow or a changed rounding mode cause rejection. These checks and the [rational controls](tests.md) test the arithmetic premises without proving a compiler or processor correct.
* An interval stores upper bounds on $-x,x$. Negation swaps the entries. Addition, subtraction, multiplication by either sign of scalar and multiplication by intervals maximize these two expressions at the appropriate endpoints. For a nonnegative multiplier the maximizing endpoint depends only on the sign of the multiplicand. The specialized `times_pos` uses positive denominators, nonnegative lengths, $L,R,b,d$, nonnegative ratios and their indicated products. Squaring uses the minimum and maximum absolute value. Reciprocals require strictly positive lower endpoints. Lower bounds such as $1-x$ in `lift` use the negative of an upward-rounded subtraction in reverse order.
* The mesh divisions by powers of two and integer powers through $1024^3$ are exact. The elapsed step $h$ is enclosed by interval division. For $0\le h\le1/64$ the alternating series for $e^{-h}$ lies between partial sums through degrees eight and nine, both evaluated outward. Multiplying the enclosing attenuations covers the exact time at every seam. The origin counts are powers of two, so the index scalings before ceiling and floor are exact.
* All error sums, rates, matrix applications and guard combinations use nonnegative upper bounds. The final frozen inclusion inequalities are checked again for each cell. Early termination, input length mismatches, failed positivity, empty intersections or failure to find a supersolution supply no certificate.
