# A fifth-outcome obstruction throughout the middle tilt range

The closed interval $127/1000\le\beta\le7/40$ is excluded at spectrum $(5,6,10)/21$ when $v$ carries $5/21$. Write $\beta=\tan\theta$, where $\theta$ is the angle from $w$ to the top eigenray. Both complex companion axes in the $(u,w)$ plane are unrestricted. The two bases containing $u$ can always select $u$, so their companion axes are unrestricted as well.

For each old-axis pair the checker finds either a single trace contradiction or an affine bound on every fifth outcome. Write $F$ for the unit Bloch vector of the normalized projection of the fifth ray onto $(u,w)$, and $b$ for the ratio of its $v$ population to its population in this plane. POVM completeness gives $\mathbb EF=0$ and $\mathbb Eb=1/2$. Thus $b>1/2+q\cdot F$ at every fifth ray for a single $q$ is impossible. The Hermitian witness proving the inequality may vary with $F$. [Derivation from the individual fifth-ray inequality](../disks/FIFTH.md)

## Certifying a lower bound for one witness

Rescale the spectrum to $(5,6,10)$ and write $C=8I+d\cdot\sigma$ on $(u,w)$, where
$d=(4\beta,0,2(1-\beta^2))/(1+\beta^2)$ and the north pole is $w$.
For $H=n\cdot\sigma-tI$, let $T=2n\cdot d-16t$ and $D=300(\|n\|^2-t^2)$. If $T<0$, $D>0$, $t\le n_z$ and both old axes admit the form, the lower bound for $b$ has scalar and vector coefficients
$$
       m=(8T^2+60tT)/D,\qquad v=(60Tn+T^2d)/D.
$$
A strictly positive $m-1/2$ suffices by averaging.

The first collection uses integer directions and thresholds. Positive polynomial denominators give seven rational coefficient bounds over the closed tilt interval. The checker rounds each valid affine lower bound to a tuple $(c,a)$ in units of $1/16384$, so $b-1/2\ge(c+a\cdot F)/16384$. It also tests extra candidate directions for a single trace contradiction. Only thresholds passing the exact scalar test enter the trace table. [Coefficient bounds](bounds.py) · [Polynomial denominator proof](../disks/FIFTH.md)

The second collection uses normals adapted to the two old patches. Each component of $d$ is bounded at the interval endpoints, rounded outwards in units of $2^{-16}$. This encloses $T$ in $[T_l,T_h]$ with $T_h<0$. The scalar numerator is a quadratic whose minimum is at an endpoint or at $T=-15t/4$. For each vector component use the lower and upper bounds of $60Tn_j$ and of $T^2d_j$; here $d_j\ge0$. Round these bounds outwards, subtract the sum of the component errors from the scalar lower bound, and obtain another valid $(c,a)$. A row with positive scalar lower bound is available for the averaged contradiction directly. All denominator, sign and interval comparisons use integers. [Adaptive bounds and closed-patch verifier](cover.cpp)

## Covering the axes and the fifth rays

An old axis is unoriented, so the three positive cube faces, including edges and corners, cover all axes after normalization. For a patch of raw vectors $x$, one threshold $t>0$ works throughout when either $n\cdot x\ge t\|x\|$ or $-n\cdot x\ge t\|x\|$ holds at all four corners. Linearity and convexity extend it over the patch. A threshold of zero admits every axis. The driver starts with all six unordered positive face pairs, including pairs on the same face. It either certifies the whole patch pair or quarters the less subdivided patch and visits every child. At the depth limit an uncovered pair causes failure.

The fifth vector is oriented, so its cover uses **all six signed faces**. For each fixed old pair, the checker tries one rational dual vector $q$ at a time. Each fifth patch needs some admissible row with $c+(a-q)\cdot(x/\|x\|)>0$, where $q$ here is also in integer units. For $c\le0$, a strict positive signed dot and the squared inequality at all corners suffice by convexity. For $c>0$, bound the raw norm from below using the distance of each Cartesian coordinate interval to zero. Then the most negative corner dot and that lower bound give a strict test throughout. Smaller admissible thresholds can supply additional rows. Combining their covered patches is valid because the same dual is used for the entire fifth sphere.

The second stage proposes normals near directions where two or three of the old constraints have equal absolute projection. It also fits a dual on sampled fifth rays. Floating point is used only to suggest those vectors. The checker rounds them to integers, verifies the exact threshold for the two closed old patches and the whole tilt interval, and subdivides every fifth patch until all pass. It can also use $b\ge0$ as a lower bound. No sample establishes an exclusion by itself.

Run `python3 -B cover/verify.py` from the Round 30 directory. It compiles the C++17 checker in a temporary directory and replays five consecutive intervals with endpoint numerators $1270,1280,1390,1510,1640,1750$ over $10000$. [Replay driver](verify.py)
