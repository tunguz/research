# The largest eigenray must put more than three quarters of its weight on the common perpendicular

Let $u,v$ be the two perpendicular repeated rays and $w$ their common perpendicular. Scale the spectrum $(5,6,10)/21$ by $21$, writing the marginal and its square as
$$
 G=5I+5aa^*+bb^*,\qquad G^2=25I+75aa^*+11bb^*,
$$
where $a,b$ are orthonormal eigenvectors for $10,6$. Let $C=|w^*a|^2$. **Every $0\le C\le3/4$ is excluded**, with no restriction on either lower eigenray, any of the four companion bases, the finite fifth Alice POVM or the finite family of finite Bob POVMs. Mixed states are included. The argument permits the word and the witness to depend on the companion bases.

## Eliminate the lower eigenrays

Swap $u,v$ if needed so $R=|u^*a|^2\ge(1-C)/2$. Rephase the coordinate axes so the projection of $a$ to $(u,w)$ has components $(\sqrt R,\sqrt C)$. Consider $H=n\cdot\sigma-tI$ on $(u,w)$ with north at $w$, extended by zero on $v$. Write $n=(x,y,z)$, $0\le t\le z$ and $\Delta=\|n\|^2-t^2>0$. Then
$$
 F=a^*Ha=(z-t)C-(z+t)R+2x\sqrt{RC}.
$$
The compression of $H$ to $a^\perp$ has trace $-2t-F$ and determinant $a^*\operatorname{adj}(H)a=-\Delta(1-R-C)$. Consequently
$$
 b^*Hb\le m(F,L)=\frac{-2t-F+\sqrt{(2t+F)^2+4L\Delta}}{2},\qquad L=1-R-C.
$$
This bound allows even a different maximizing $b$ for each witness. It remains valid when $L=0$. For fixed $F$, $m$ increases weakly in $L$. For fixed $L$, increasing $F$ by $d\ge0$ lowers $m$ by at most $d$ by the reverse triangle inequality for the norm in the square root. Hence **both** $5F+m$ and $75F+11m$ increase in $F$. If $F\le F_*$ and $L\le L_*$, lower bounds for the two negative traces are
$$
 T_*=10t-5F_*-m(F_*,L_*),\qquad S_*=50t-75F_*-11m(F_*,L_*).
$$
When both are positive and $T_*S_*>300\Delta$, the summed determinant inequality is violated, since $\det G=300$ and $\sigma_2(H)=-\Delta$. This inequality is necessary for every word whose first four selected perpendiculars admit $H$. [Word and trace derivation](../../round31/padded/PROOF.md)

## Closed intervals for the top weight

Take $l\le C\le h$ and set $L_*=(1-l)/2$. For $x\le0$ the maximum of $F$ at each $C$ occurs at $R=(1-C)/2$, giving the convex function
$$
 f(C)=\big[z(3C-1)-t(1+C)\big]/2+x\sqrt{2C(1-C)}.
$$
Thus $F_*=\max(f(l),f(h))$ suffices. For $x>0$ the expression $F$ increases with $C$ at fixed $R$, and increasing $C$ relaxes the lower constraint on $R$. For an upper bound drop the upper constraint $R\le1-C$ and set $C=h$. Maximizing the quadratic in $\sqrt R$ now gives $f(h)$ when $2x^2h\le(z+t)^2(1-h)$, and $h(z-t+x^2/(z+t))$ otherwise. In the latter case the checker skips the direction if $z+t=0$.

For each direction the verifier chooses a threshold in units of $1/4096$ by bisection. The final value has to pass the strict trace test itself. It scales $n,t$ by $4096$ and rounds $F_*$ and $m$ upward in units of $10^{-12}$ with integer square roots, accounting for the sign of $x$. This arithmetic loses only potentially usable witnesses.

## All companion geometries

Choose $u$ in both bases through $u$. Their perpendicular compressions are nonnegative since $z\ge t$. In a basis through $v$, with unoriented qubit axis $A$ in $(u,w)$, one companion has nonnegative expectation iff $|n\cdot A|\ge t$. Select its mate to make the compression nonnegative. It suffices to prove that every pair of such axes admits a common witness.

Represent each axis by a point on a positive face of the cube, rescaled to a unit vector. Begin with all six unordered pairs of faces, including repetitions. For $t>0$ the checker verifies the same signed inequality $\pm n\cdot p\ge t\|p\|$ on all four corners of a patch. It extends to the patch by linearity and convexity. Threshold zero admits the full face. The verifier quarters the larger patch whenever no common witness is found, testing all children or failing at the depth bound. This covers the boundaries, complex phases, and coincident axes exactly. The archived integer directions came from cube shells, and the verifier reconstructs every threshold and inclusion independently.

| Closed $C$ interval | Directions | Closed axis pairs |
|---|---:|---:|
| $[0,1/4]$ | 196 | 1,251 |
| $[1/4,11/20]$ | 138 | 5,808 |
| $[11/20,7/10]$ | 260 | 4,245 |
| $[7/10,73/100]$ | 741 | 4,755 |
| $[73/100,3/4]$ | 2,215 | 12,831 |
| Total | 3,550 | 28,890 |

Run `python3 -B verify.py` in this directory. Only the Python standard library is needed. [Exact verifier](verify.py) · [Direction archive](normals.json)
