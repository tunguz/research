# The early joint inequalities directly from the RT series

[Computation](early.py) · [Certificate](early.json) · [Arithmetic and negative controls](early_tests.py) · [Joint trace required in the dispersion proof](../../paper/stage4_dispersion/weak.tex)

## Result and scope

For the light ray issued at initial radius one, the required simultaneous bounds through the section at radius clock $(n_*-4)T$ follow from the hypotheses below. The 4096 closed optical cells give, after all physical allowances,

$$
 .269602644\le k_b\le .503297402,\qquad |q_b|\le .327654445,\qquad |W|\le .187688797 .
$$

Here $W=Q_b$, where $Q=rh_r$, $h=(r\psi)_r$, $q=h-\psi$ and $k=(1-2m/r)^{-1}-1$. Bounds in different columns of a row hold jointly. Counts include both rows whenever a box touches a shared boundary.

| Closed $k_b$ interval | Boxes touching | Lower bound on $\lvert q_b\rvert$ | Required | Upper bound on $\lvert W\rvert$ | Required |
|---|---:|---:|---:|---:|---:|
| [0, .470] | 3084 | 0 | 0 | .187688797 | .202 |
| [.470, .490] | 385 | .153892697 | .124 | .165362352 | .178 |
| [.490, .500] | 320 | .196188024 | .150 | .144961905 | .169 |
| [.500, .510] | 313 | .227134030 | .165 | .124818999 | .162 |
| [.510, .520] | 0 | — | .180 | — | .155 |

The inputs are the [raw refined RT table](../../output/verification/inputs/rt/README.md), the [RT frame identities and joint error](../rt-independent/geometry/README.md) and the [matched errors in Theorem 1.1 of the transfer supplement](../../paper/stage4_transfer/stage4-transfer.tex). The assumed error is $\epsilon=2^{-277}$ in the Stage 1 joint weighted norm, including the scalar parameter $\nu$. For each physical edge time in the stated range, the matched errors bound the differences from the RT solution at the **same** radius clock by $(1.1\cdot10^{-6},8.5\cdot10^{-8},1.7\cdot10^{-7})$ in $(k_b,q_b,W)$, respectively, after restoring signs. This calculation does not reprove the matched induction. The predecessor, signed cut and later trajectories require their own comparisons.

The program reads no fitted periodic field, phase estimate, saved edge samples, sweep report or original implementation. The edge formulas and the idea of using the algebraic metric identity are also discussed in the independent negative-branch referee's derivation, §5. Here all Fourier and interval operations use integers, with no round-to-nearest grid evaluation or transcendental library.

## Recovering the observables

Use the RT notation $a,B_-,C_-,F_-$ for the four fields, $x$ for the RT radial variable and $\tau$ for optical time. A hat reflects the radial argument. Define

$$
 D_\pm=\pm\partial_\tau+\nu(1\pm x)\partial_x,\qquad
 b=B_-(\tau,1),\quad c=B_-(\tau,-1),\quad v=F_-(\tau,-1).
$$

The letter $b$ in this note denotes the RT endpoint, distinct from the Bondi lapse average. Let $c_x$ and $v_x$ denote the radial derivatives of the unreflected fields evaluated at $-1$. At $x=1$ set

$$
 A=\nu+(a(\tau,1)-b+c)/2,\qquad H=\nu+c,\qquad G=\nu-b .
$$

The edge is $x=1$ on the incoming generator. Along outgoing rays $D_+\log r=\nu/x+\widehat B_-$ and $D_+\phi=-\widehat F_-$, with $\psi=\phi/\sqrt2$. In particular $r\partial_r=D_+/H$ at the edge on the outgoing cone. Before evaluation at the edge the ratio giving $q$ is $-\widehat F_-/[\sqrt2(\nu/x+\widehat B_-)]$. Its numerator field and denominator field have derivatives along $D_+$ equal there to

$$
 V=v_\tau-2\nu v_x,\qquad J=c_\tau-2\nu(\nu+c_x).
$$

Since $Q=q+r\partial_r q$, this proves

$$
 q_{\rm RT}=-\frac{v}{\sqrt2 H},\qquad
 Q_{\rm RT}=q_{\rm RT}-\frac{V-vJ/H}{\sqrt2 H^2}.
$$

In the RT metric the squared radius gradient equals $e^{2\zeta}(D_+r)(D_-r)$. At the edge $D_- \log r=G$, $r=e^{-\zeta}/A$, so

$$
 1+k_{\rm RT}=\frac{A^2}{HG}.
$$

Independently, the equation $\Omega^-_2=0$ at $x=1$ gives $c_\tau+\nu(a+b)+(a-b+c)^2/4+2bc=0$. Hence $A^2=(\nu-2b)H-c_\tau$ and $k_{\rm RT}=(-b-c_\tau/H)/G$. Every box must overlap this second enclosure. Only the first formula is used for the bounds. The speed of the radius clock is $G$ as $D_-=-\partial_\tau$ at $x=1$. The certified lower bound $.247098188$ shows it is strictly positive. The temporal parity of the RT fields makes $k_{\rm RT}$ periodic under a $2\pi$ shift, and reverses both $q_{\rm RT}$ and $Q_{\rm RT}$. A cover of all $\tau\in[0,2\pi]$ suffices, regardless of the initial phase or number of echoes.

## Exact reduction of the dyadics

The parser checks both archive and original byte hashes, then checks dimensions, offsets, exponents, temporal parity, reality of the zero mode and radial parity of $a$ in the three fields used. The $C_-$ field does not enter these expressions. A table field has the expansion

$$
 \sum_{m=0}^{449}\sum_{j=0}^{1349} d_m d_j T_j(x)
 \operatorname{Re}(p_{mj}e^{im\tau/2}),\qquad d_i=2-\mathbf 1_{i=0},
$$

with $p_{mj}$ Gaussian integers times $2^{-650}$. For each $m$ sum the radial rows exactly using $T_j(1)=1$, $T_j(-1)=(-1)^j$ and $T'_j(-1)=(-1)^{j-1}j^2$ for $j\ge1$. Time differentiation multiplies by $im/2$. The eight polynomials for $A,H,G,v,v_x,v_\tau,c_x,c_\tau$ all have integer numerators over $2^{651}$.

The weighted RT error has factors $(65/64)^m(5/4)^j$ in the absolute coefficient sum with weights $d_m d_j$. Consequently the individual field values are within $\epsilon$, the endpoint radial derivatives within $180\epsilon$, and the time derivatives within $2080\epsilon$. The last two multipliers follow from

$$
 \sum_{j\ge1} j^2(4/5)^j=180,\qquad
 \sum_{m\ge1}(m/2)(64/65)^m=2080.
$$

These bounds multiply the full error and thus cover omitted frequencies as well. We allow $\epsilon$ for $\nu$, $3\epsilon$ for $A$ and $2\epsilon$ for each of $H,G$.

## Dyadic Fourier transform and closed-cell estimates

Use $N=8192$ nodes $\tau_i=4\pi i/N$ over the full period. Store every interval as two integers in units $2^{-320}$. Multiplying the four endpoint pairs and dividing out the scale with floor and ceiling encloses each product. Division by a positive interval uses the smaller of the two lower-endpoint quotients and the larger of the two upper-endpoint quotients, rounding out. Integer square root at the rescaled lower endpoint and one plus the integer square root at the rescaled upper endpoint enclose the square root. There is no fixed-width overflow. Positivity is tested before division.

For $0\le j<N/2$ enclose $\exp(2\pi i j/N)$ recursively. The size-four table is $(1,i)$. Even indices come from the half-size table. For odd indices in the first quadrant take the positive square roots of $(1+c)/2,(1-c)/2$ with $c=\cos(4\pi j/N)$ from the previous table. Reflect across the imaginary axis for the second quadrant. Thus neither a numerical $\pi$ nor an assumed error on a sine evaluation enters the transform.

The real part of the positive-exponent discrete Fourier transform of each zero-extended coefficient vector gives its vertex values. Splitting the frequency sum into even and odd indices produces transforms $U,V$ on the half-size grid. The two values at indices $j,j+N/2$ are $U_j\pm e^{2\pi i j/N} V_j$. Iterating that identity gives the bit-reversed input order and successive doubling of the block size in the program. Each complex product uses interval real and imaginary parts. The shortcut for a zero second input is used only for two singleton zeros.

For a raw polynomial $p$ let $M_l(p)$ denote the sum of absolute real and imaginary parts of the coefficients times $(m/2)^l$. It bounds $|p^{(l)}|$. On each closed cell a scalar chord has error bounded by

$$
 \frac{(4\pi/N)^2}{8}\,M_2(p) \le \frac{32}{N^2} M_2(p).
$$

This is the linear interpolation remainder and $\pi<4$. Enlarge the hull of the two nodal intervals by this amount and the RT field correction. These intervals give $q_{\rm RT},Q_{\rm RT}$ and the secondary check of $k_{\rm RT}$ directly.

For the primary $k_{\rm RT}$ estimate keep the ratio of two chords. Use $P=A^2$ and $D=HG$. For either product of raw polynomials $u,v$ with respective corrections $e_u,e_v$, the error between the **true product** and the chord of the **raw product** is bounded by

$$
 E_{uv}=\frac{32}{N^2}(M_2(u)M_0(v)+2M_1(u)M_1(v)+M_0(u)M_2(v))
       +e_u M_0(v)+e_v(M_0(u)+e_u).
$$

Write the two product errors as $E_P,E_D$. The ratio $r_*$ of the raw chords belongs to the hull of their endpoint ratios by positivity of the denominator chord. The true $H,G$ have positive lower bounds $h_*,g_*$ from the scalar enclosures. Subtract $r_*D$ from $P$, using the exact cancellation between chords. This gives

$$
 |P/D-r_*|\le (E_P+\sup|r_*|E_D)/(h_*g_*).
$$

The program pads that ratio hull, then subtracts one. This preserves the correlation between $P$ and $D$ without requiring derivative estimates on their quotient.

## Physical transfer and replay

Add the matched allowances to the three final RT intervals. For each closed interval $[l,u]$ for $k_b$ activate every strip $[i/1000,j/1000]$ with $1000l\le j$ and $1000u\ge i$. On each active strip take the lower bound for the absolute value of $q_b$ (zero for a sign-straddling interval), and the upper bound for $|W|$. Compare both by integer cross multiplication. The overall bound $|q_b|\le .340$ and nonnegative $k_b<.520$ are also checked per cell. Decimal bounds in the report are rounded out after these comparisons.

From the repository root, using Python 3.10 or later with its standard library, run

~~~sh
r=review/negative-independent
python3 -B -S "$r/early.py"
python3 -B -S "$r/early.py" --check
python3 -B -S "$r/early.py" --double
python3 -B -S "$r/early_tests.py" -v
~~~

The first command reads only the compressed RT table as numerical input. The second recomputes the entire cover before comparing the result with [early.json](early.json). The digest of padded boxes is taken over ASCII lines containing one-based cell index and the low and high integer endpoints in the order $k_b,q_b,W$, separated by single spaces with LF endings. The third command repeats the proof at twice the resolution. With 8192 half-period cells the bounds are $k_b\in[.269602787,.503297199]$, $|q_b|\le.327649642$, $|W|\le.187504516$. All eleven controls passed, including exact eighth-root DFT tests in $\mathbb Q(\sqrt{2})$, signed interval arithmetic against rationals, knot incidence and rejection of a corrupted metric formula.
