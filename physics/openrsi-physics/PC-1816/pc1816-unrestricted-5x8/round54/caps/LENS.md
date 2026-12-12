# Rational bounds for the lens areas

Let the two absolute-value caps have threshold $t\ge 1/\sqrt2$ and let $s$ be the squared overlap of their unit centers. Choose signs so that $c=\sqrt{s}=\cos\theta\ge0$. Only the two same-sign intersections can have positive area. Write $d=2t^2-1$. The probability $p_t(s)$ is zero for $c\le d$.

For $d<c<1$ form a spherical triangle with vertices the two centers and one of the two boundary crossings. Its sides are $\theta,\arccos t,\arccos t$. By the spherical cosine formula the two angles at the centers are $\alpha$ and the third angle is $\beta$, with
$$
 \cos\alpha=\frac{t}{\sqrt{1-t^2}}\sqrt{\frac{1-c}{1+c}},
 \qquad \cos\beta=\frac{c-t^2}{1-t^2}.
$$
One lens consists of two cap sectors of azimuth $2\alpha$, less the quadrilateral formed by two copies of the triangle. Its area is $4\alpha(1-t)-2(2\alpha+\beta-\pi)$. There are two such lenses on a sphere of area $4\pi$. Consequently
$$
 p_t(c^2)=\frac{\pi-\beta-2t\alpha}{\pi},\qquad
 \frac{d}{dc}p_t(c^2)=\frac{\sqrt{c-d}}{\pi(1+c)\sqrt{1-c}} .
$$
Endpoints use continuity, with $p_t(1)=1-t$.

Use the larger caps of threshold $1/\sqrt2$ for the reference bound $f$. With $y=\sqrt{c/(1-c)}$ this gives
$$
 p_{17/24}(s)\le f(s)
 =\frac{2\arctan y-\sqrt2\arctan(\sqrt2\,y)}{\pi},\qquad
 f'(s)=\frac{1}{2\pi(1+c)\sqrt{c(1-c)}} .
$$
The derivative decreases and then increases, with minimum at $c_*=(1+\sqrt{17})/8$. These signs follow by differentiating the squared denominator. In particular $3/5<c_*<\sqrt{42/100}$.

On a box $l\le s\le r$ the bound $f(r)$ is always used. When $l\le42/100$, each tangent at a squared cosine with cosine at most $3/5$ is an upper bound up to $c_*^2$ by concavity. Take the larger of its intercept and the intercept of the parallel line through $(r,f(r))$. This line remains an upper bound above $c_*^2$ by convexity and the two endpoint checks. The checker first rounds the tangent slope upwards and its intercept upwards. This can only raise it on nonnegative arguments. It then increases the intercept further if necessary at $r$.

For $l>42/100$ use the sharper bound
$$
 p_{17/24}(s)\le g(s)=7/24-\tfrac{99}{100}\big(1-1/\sqrt2-f(s)\big).
$$
Indeed on this range the derivative with respect to $c$ of the true probability divided by the reference derivative equals $\sqrt{1-1/(288c)}\ge99/100$. Integrate from $c$ to one. The function $g$ is convex so a chord through upper bounds at $l,r$ suffices. Rounding the chord slope upwards while fixing the left endpoint only increases the bound.

## Arithmetic in the verifier

[lens.py](lens.py) computes with fixed denominators. It uses integer square roots rounded down, with one extra unit for an upper bound. The first arctangent in $f$ uses an upper bound on $c$ and the subtracted arctangent uses a lower bound. The function $z\mapsto z/(1+\sqrt{1+z^2})$ is increasing on the positive half-line and halves the arctangent. Three applications reduce the argument below $1/5$, checked directly. For an upper result at each step divide the current upper input by a lower bound on its own denominator and round upwards. Reverse the rounding for a lower result.

On the reduced interval the alternating Taylor series with 25 terms ends in a positive term and gives an upper bound, and 26 terms give a lower bound. Powers and divisions are rounded in the direction required by each term's sign. Multiply the sum by eight. The same method at one gives bounds for $\pi=4\arctan 1$. The denominators for box coordinates, line coefficients and intermediate trigonometric bounds are respectively $2^{96}5^{10}$, $10^{18}$ and $10^{38}$. All endpoints and split midpoints must be exactly representable. The [control](control.py) checks the enclosure for $\pi$ against a separate Machin series and performs spot checks, including the variation identities used in the six-ray argument.

## Optional regeneration

Only the supplied certificate and the Python checker are needed for replay. To generate a new candidate tree in this directory run

~~~sh
c++ -std=c++17 -O3 -march=native generate.cpp -o /tmp/cap-search
/tmp/cap-search > /tmp/cap-tree && gzip -9nc /tmp/cap-tree > /tmp/cap-tree.gz
python3 -B verify.py /tmp/cap-tree.gz
~~~

The [search](generate.cpp) uses a floating-point [simplex](simple.hpp), with small allowances for rounding in the lens inequalities. The resulting tree can depend on the compiler and machine. Only a full exact replay certifies a tree.
