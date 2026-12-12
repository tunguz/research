# A fixed fifth outcome can have marginal probability above one third

Tests at a single fifth ray cannot force its marginal probability below $1/3$ throughout this profile. At the explicit complex geometry below, $p_w=10/29$ and **all 81 words ending in $w$** have positive decompositions. Other fifth outcomes still impose constraints. In fact the full fifth basis through $w$ is excluded by Round 22. [Full-basis theorem](../../round22/endpoint/FIFTH.md)

Use coordinates $(u,v,w)$ and $G=\operatorname{diag}(17/20,21/20,1)$ before division by its trace $29/10$. For a companion ray in the $(e,w)$ plane record its slope $s$ by writing the ray as $e-\bar s\,w$. The following four rows each specify an orthogonal basis.

| Repeated ray | Companion plane coordinate $e$ | Slopes of the two companion rays |
|---|---|---|
| $v$ | $u$ | $1,-1$ |
| $v$ | $u$ | $i,-i$ |
| $u$ | $v$ | $2/3,-3/2$ |
| $u$ | $v$ | $-2/3,3/2$ |

For each four-letter prefix, the [standalone rational checker](column.py) constructs positive rank-one contributions from the selected old rays and assigns the residual to the fifth outcome. It verifies orthogonality of each contribution to its assigned ray and checks that the residual annihilates $w$ and has positive semidefinite $2\times2$ anchor block. The same marginal works in all 81 checks. Each word may have its own decomposition.

When a prefix contains an anchor, assign $ww^*$ to that occurrence. In the other sixteen prefixes an atom has the form $yy^*$ with $y_w=1$. An atom for an old ray of slope $s$ must have $y_e=s$. For the two choices from the real planes with opposite slopes $\pm2/3$, take their two atoms with equal weights. For opposite slopes $\pm3/2$, allocate weights $(4/15,4/15,7/30,7/30)$ across the four old bases. For the two same-sign cases, allocate $7/30$ to each of the first two bases and $8/15$ to the ray of slope of magnitude $2/3$. The other anchor coordinates in the checker cancel the residual's last column exactly.

An orientation-independent relaxation can also miss the tracial marginal at every fifth ray. For each anchor $e=u,v$, permit a Hermitian word separator to certify all rotations by either requiring positivity on $e^\perp$, or by requiring that every orthonormal pair in $e^\perp$ contains some ray whose perpendicular compression is positive. Under the second option, positivity on one plane through $e$ forces $H_{ee}\ge0$, and choosing a complementary pair with equal diagonal expectations in $e^\perp$ forces $\operatorname{tr}_{e^\perp}H\ge0$. Their sum gives $\operatorname{tr}H\ge0$. If both anchors instead use the first option, all three coordinate diagonal entries are nonnegative. Therefore $I/3$ passes every separator in this relaxation simultaneously, independent of the fifth outcome.
