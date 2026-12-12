# The symmetric arc from $C=9/10$ through $C=1$

Let $s=1-C$. In the orthonormal frame of the two repeated rays and their common perpendicular take
$$
 a=(\sqrt{s/2},\sqrt{s/2},\sqrt{1-s}),\qquad
 b=(1,-1,0)/\sqrt2,\qquad G=5I+5aa^*+bb^*.
$$
**For $0\le s\le1/10$ the marginal $G/21$ excludes the perpendicular type 3 profile for all companion bases.** This includes the full range from the symmetric point at $C=19/20$ up to the endpoint where $w$ is a marginal eigenray. The [Round 32 middle-eigenray result](../../round32/qubit/PROOF.md#using-the-middle-eigenray) and [lower band](../../round32/structure/PROOF.md) already cover $C\le9/10$ since $b_w=0$. Thus every $0\le C\le1$ is excluded in this family. As in the [point proof](PROOF.md), arbitrary finite fifth Alice POVMs and finite collections of finite Bob POVMs are allowed.

## Closed-interval bounds

We use the same two lists of forms and the same fifth-outcome inequality as in the [operator ball proof](PROOF.md#the-same-fifth-outcome). Here $D=\det G=300$ identically. The common anchor diagonal, $ww$ diagonal, $iw$ coupling and $uv$ coupling for $G$ and $G^2$ are, respectively,
$$
 (11/2+5s/2,\ 10-5s,\ h,\ -1/2+5s/2),
 \qquad
 (61/2+75s/2,\ 100-75s,\ 15h,\ -11/2+75s/2),
 \quad h=5\sqrt{s(1-s)/2}.
$$
Both $uv$ entries are nonpositive on this entire arc. In each test let $P,Q$ be simultaneous lower bounds on $-\operatorname{tr}(GH)$ and $-\operatorname{tr}(G^2H)$ over a closed interval $l\le s\le r$. We require $P,Q>0$ and $PQ>300(-\sigma_2(H))$.

For an ordinary entry $(x,y,z,t)$ put $p=(3z-t)/2\ge0$. A lower bound $m$ for $p s-x\sqrt{2s(1-s)}$ gives
$$
 P=\tfrac{11}{2}(z+t)-10(z-t)+5m,\qquad
 Q=\tfrac{61}{2}(z+t)-100(z-t)+75m.
$$
When $x\le0$ the minimum occurs at $l$. For $x>0$ the function is convex and its derivative at $s>0$ is nonnegative precisely when
$$
 2p^2s(1-s)\ge x^2(1-2s)^2.
$$
At zero this comparison correctly puts the minimum to the right. Test both endpoints to decide if either minimizes the expression. If the minimum is interior, its value is $(p-\sqrt{p^2+2x^2})/2$, obtained by setting the derivative to zero.

For a [regular pair](PROOF.md#combining-two-regular-entries), write $e$ for the anchor trace of $H$, $R$ for an upper bound on $r_1r_2$, and $u=\Re(\zeta_1+\zeta_2)$. Put
$$
 F(s)=-5s(1+e/2-R)-10u\sqrt{s(1-s)/2},\qquad m=\min(F(l),F(r)).
$$
The coefficient $1+e/2-R$ is checked nonnegative. For $u\ge0$, $F$ is nonincreasing, and for $u<0$ it is concave. Thus $m$ is a lower bound on the entire interval, and bounding the $uv$ coupling by magnitude gives
$$
 P=10-\tfrac{11}{2}e-R+m,\qquad
 Q=100-\tfrac{61}{2}e-11R+15m.
$$
The costs are unchanged from the point proof. For an [extreme self pair](PROOF.md#combining-two-extreme-entries) set $e=2r_i^2$, $R=r_i^2$, $u=2\Re\zeta_i$ and use the same formula with cost $4r_i^2$. At any fixed $s$ the argument by averaging the two self bounds applies, since the coefficients of $r_1r_2$ in the negative trace estimates are $-12$ and $-72$. This verifies every combination of two extreme entries.

## Replay

Run `python3 -B arc.py` here with the Python standard library. The [verifier](arc.py) reads [eleven certificates](arc.txt), each starting with the two endpoints of the closed $s$ interval in thousandths followed by two lists in the [point format](PROOF.md#exact-replay). It checks the intervals meet exactly and cover $[0,1/10]$. It imports the exact closed-patch cover and outward square roots from [verify.py](verify.py). Thresholds, sign tests and comparisons with the trace costs use integer or rational arithmetic. All radical bounds use integer square roots at precision $10^{-12}$.

| $1000s$ | First list patch pairs | Second list patch pairs | Regular cross pairs | Extreme self checks |
|---|---:|---:|---:|---:|
| $[0,3]$ | 20,643 | 19,683 | 861 | 0 |
| $[3,10]$ | 12,873 | 22,359 | 861 | 0 |
| $[10,20]$ | 24,669 | 18,813 | 1,800 | 13 |
| $[20,30]$ | 27,627 | 17,703 | 1,007 | 19 |
| $[30,40]$ | 10,815 | 12,261 | 6,432 | 29 |
| $[40,50]$ | 11,745 | 13,113 | 3,811 | 30 |
| $[50,60]$ | 7,581 | 8,889 | 5,842 | 28 |
| $[60,70]$ | 13,791 | 8,169 | 1,771 | 23 |
| $[70,80]$ | 8,532 | 6,366 | 3,384 | 26 |
| $[80,90]$ | 9,126 | 4,248 | 3,589 | 30 |
| $[90,100]$ | 10,236 | 6,666 | 1,357 | 24 |

Together the two lists certify 295,908 closed pairs of axis patches, with 30,715 regular cross pairs and 222 extreme self checks.
