# All formal stationary orders near three bifurcation seeds

**Result.** In the local non-affine family near each homogeneous seed of order $n=0,1,4$, almost every set of parameters admits a unique formal stationary biaxial vacuum extension in the [trace-one gauge](local.md). The coefficients solve the equations to every transverse Taylor order. The exceptional set is meagre and has measure zero. Along **any** real analytic path through the seed in the local family there are at most countably many exceptional parameter values. In particular, one can choose genuinely non-Kerr examples arbitrarily close to each of the three seeds.

This result leaves convergence open. The formal expansion alone gives no collar solving the exact Einstein equations and no control at conformal infinity. The argument gives no all-orders conclusion at the two specific finite amplitudes in [the separate interval proof](local.md). Those examples require their own tests.

The new input is a nonresonance theorem at the three homogeneous seeds. In degree $n=4$ it follows from elementary sign tests. Degrees $n=0,1$ involve simultaneous Pell equations. The arithmetic checks use SymPy, python-flint and exact integers. Run the [checker](local_seeds.py) in this directory with assertions enabled.

~~~sh
python3 -B local_seeds.py
~~~

## From a seed to nearby horizons

At each seed we show
$$
 \ker(\mathcal O_K^{(2)}-p(p+1))^{U(1)^2}=0
 \qquad\text{for every integer }p\ge1.
$$
The kernel is on smooth symmetric trace-free section tensors. The operator and its role in the nonlinear Taylor recurrence are given in [the local calculation](local.md#gauge-and-einstein-recursion). The power $p$ refers to transverse order, independent of $n$.

Use the [analytic family](../../BIFURCATION.md#3-existence-regularity-and-local-uniqueness) in a small connected parameter ball at the seed. The integral equation gains derivatives and remains analytic into each required finite $C^k$ space by successive substitution. In fixed primitive angular coordinates and fixed smooth polar charts the section data depend analytically on the parameters. Indeed the axis factors divided out are fixed simple zeros in $x$, the circle normalizations are analytic with positive denominators, and the polar smoothness conditions cancel the apparent singularities. Trace-free projection identifies the tensor bundles with the seed bundle. Thus for each fixed $p$ these are analytic families of elliptic Fredholm maps between fixed invariant $H^2$ and $L^2$ spaces. They have index zero by self-adjointness on the corresponding geometric spaces.

Locally, invertibility is decided by an analytic finite matrix determinant. Split domain and range at a parameter using the kernel and cokernel and eliminate the invertible complementary block. On any real analytic path starting at the seed, the determinant cannot vanish identically on an interval. In overlapping neighborhoods this follows successively from invertibility at the seed and the identity theorem. Hence the singular parameters are discrete along each path for fixed $p$. In the ball the singular set for this $p$ is closed, with empty interior and measure zero by restricting to radial lines and integrating in polar coordinates. A countable union over $p$ gives the stated exception. At every remaining parameter the smooth [Einstein induction](local.md#gauge-and-einstein-recursion) applies for all $p$. Even a smooth metric realizing these infinite jets by Borel extension would only have Einstein residual flat at the horizon.

## Homogeneous characteristic polynomial

Write
$$
 X=(n+1)(n+6)/10,\quad h=5X,\quad c=5(1+3X)=5+3h,\quad
 S=4j(j+1),\quad M=(4+12X)p(p+1),\quad d=4+6X .
$$
Thus $c=14,26,80$ respectively. Here $c$ is only an arithmetic parameter. On the homogeneous seed the invariant angular modes split into the standard axisymmetric harmonics of degree $j$. The scalar, two spin-one and two spin-two components occur from $j=0,1,2$ respectively. Equivalently the invariant tensors on the Hopf bundle decompose into a scalar, a horizontal one-form and a horizontal trace-free two-tensor on the round base. Gradients and their rotations, and trace-free Hessians and their rotations, produce the two pairs. The basis with associated Legendre factors in [the local calculation](local.md#a-priori-tail-bound) gives completeness.

For $j\ge2$, [Durkee and Reall (B.58)](https://arxiv.org/pdf/1012.4805), specialized and factored in [the symbolic derivation](../durkee_reall.py), gives the two determinant factors
$$
 Q=(S+4d-M)(S-8-M)-4d(S-8),\qquad
 P=(S+24+32X-M)Q-12Sd(S-8-M).
$$
For $j=1$ dropping the absent spin-two entries divides $P Q$ by $M^2$, since $S=8$. This does not change the zero test. For $j=0$ only $(24+32X)/(4+12X)$ occurs and is strictly between 2 and 6. See also the [reduced harmonic blocks](../spectrum/weyl.py). Thus it suffices to rule out both determinant zeros at integers $j,p\ge1$.

Put $y=5j(j+1)-cp(p+1)$ so $S-M=4y/5$. Expansion gives
$$
\begin{aligned}
 Q=0 &\iff y(y-10)=2c(c+5)p(p+1),\\
 P=0 &\iff f(y)=8c(c+5)p(p+1)(y+2h),\\
 f(y)&=y(y-10)(y-30-10h).
\end{aligned}
$$

**Cubic.** Since $f(-2h)\ne0$, $y+2h$ must be a nonzero signed divisor of $f(-2h)$. The checker enumerates 84, 144 and 300 signed divisors, respectively. For each it tests whether the required quotient for $p(p+1)$ and then $(y+cp(p+1))/5$ are both products of consecutive positive integers, using $4u+1$ a square. None qualify.

**Quadratic at $n=4$.** For $p\ge3$, the values of $Q$ at $j=4p-2,4p-1,4p+4,4p+5$ in that order are
$$
1920p(2p-5),\quad -1152p(2p+7),\quad
-1152(p+1)(2p-5),\quad 1920(p+1)(2p+7).
$$
Both roots in $S$ therefore lie strictly between consecutive harmonics. For $p=1$ there is a spurious root at $j=0$ and the other root lies between 7 and 8. For $p=2$ the brackets are $(5,6)$ and $(11,12)$. The code checks the identities by interpolation at five distinct points, sufficient since the degrees are at most four.

## Simultaneous Pell descent at $n=0,1$

For $Q=0$ write
$$
 u=y-5,\quad v=2(y+c)=2u+2(c+5),\quad
 D=c(c+5)/2,\quad E=10(c+5),\quad A=25-D,\quad B=4c^2-E .
$$
Eliminating $p(p+1)$ gives $y(y+2c)=10(c+5)j(j+1)$. Consequently
$$
 u^2-D(2p+1)^2=A,\qquad v^2-E(2j+1)^2=B.
$$

| $c$ | $D$ | $A$ | $E$ | $B$ | $\varepsilon$ | $\eta$ |
|---:|---:|---:|---:|---:|---|---|
| 14 | 133 | $-108$ | 190 | 594 | $2588599+224460\sqrt{133}$ | $52021+3774\sqrt{190}$ |
| 26 | 403 | $-378$ | 310 | 2394 | $669878+33369\sqrt{403}$ | $848719+48204\sqrt{310}$ |

The displayed positive units have norm one, with logarithms in $(11,16)$. No minimality assumption on them is needed. Define
$$
 \alpha=|u|+(2p+1)\sqrt D=a\varepsilon^m,\qquad
 \beta=|v|+(2j+1)\sqrt E=b\eta^l .
$$
Choose $m$ so that $\sqrt{|A|/\varepsilon}\le a<\sqrt{|A|\varepsilon}$ and similarly for $l,b$. Both exponents are nonnegative as $\alpha\ge\sqrt{|A|}$ and $\beta\ge\sqrt B$. Multiplication by the inverse unit preserves integral coordinates. Writing $a=x+z\sqrt D$, both $a$ and its conjugate are bounded in modulus by $\sqrt{|A|\varepsilon}$. Hence $z^2D\le2|A|\operatorname{Re}_{\mathbb Q}(\varepsilon)$ where the last factor is the **rational coefficient** of the unit. Enumerate all integer $z$ satisfying this bound and both signs of $x$ with $x^2=Dz^2+A$, retaining positive $a$. Do the same for $b$. The resulting superset has 120 and 112 pairs respectively, with $-10<\log a,\log b<12$.

Suppose $L=\max(m,l)\ge15$. Then $\max(\alpha,\beta)>e^{11L-10}$, forcing $|u|>100$ since otherwise both quantities would be below 600. The signs of $u,v$ agree and $|v|>138$. Since $2|u|=\alpha+A/\alpha$ and $2|v|=\beta+B/\beta$,
$$
 \left|\ |2\alpha-\beta|-4(c+5)\right|
 \le 2|A|/\alpha+B/\beta <26.
$$
Thus $0<|2\alpha-\beta|<150$ and $\beta>e^{11L-11}$. In particular
$$
 0<|\Lambda|=\left|(2a/b)\varepsilon^m\eta^{-l}-1\right|
 < e^{17-11L}.
$$
Use [Matveev's explicit bound as stated in Jeong and Park, Theorem 2](https://hrcak.srce.hr/en/file/485505#page=2), for three positive algebraic numbers in a real field of degree at most four. All height parameters can be taken as 1000. Indeed the units have logarithmic height below 16, and $a,b$ are algebraic integers with both conjugates of modulus below $e^{18}$ by the enumerated logarithmic bounds and their norms. Thus $h(2a/b)\le\log2+h(a)+h(b)<37$ for absolute logarithmic height, and the real logarithms also meet the bounds. With exponent bound $L$ the theorem gives
$$
 \log|\Lambda|>-10^{23}(1+\log L)
$$
since $1.4\cdot30^6\cdot3^{4.5}\cdot4^2(1+\log4)\cdot1000^3<10^{23}$. Comparison with the upper bound yields $L<10^{30}$.

For each row choose the respective integer
$$
 q=17181614112856925716205385590716459805,\qquad
 q=190697522209883797828071853773500447638 .
$$
With $\|z\|$ denoting distance to the nearest integer, the checker verifies by 384-bit Arb enclosures
$$
 q<10^{40},\qquad
 \left\|q\frac{\log\varepsilon}{\log\eta}\right\|<10^{-35},\qquad
 \left\|q\frac{\log(2a/b)}{\log\eta}\right\|>10^{-4}
$$
for every candidate pair. But the last distance is at most
$$
 m\,10^{-35}+q\frac{|\log(1+\Lambda)|}{\log\eta}
 < 10^{-5}+10^{40}\frac{2e^{17-11\cdot15}}{11}<10^{-4},
$$
a contradiction. Hence $m,l<15$. Finally the code generates the first Pell coordinate for all reduced $a$ and $0\le m<15$ by exact integer multiplication. For $\alpha=x+z\sqrt D$ it tests $x\ge0$, $z=2p+1\ge3$ odd, and both $y=5\pm x$. None produce a positive integer $j$ with $5j(j+1)=y+cp(p+1)$. This finishes the simultaneous exclusion.
