# Independent real frames with one missing coordinate at each input

Consider four inputs per party with four distinct directions per input. Use the [Round 63 common amplitude representation](../../round63/joint/PROOF.md) with Alice conjugated and $S=\sqrt G$ positive diagonal. Suppose every input is a real measurement followed by a diagonal unitary, independently chosen at each input in this one Schmidt basis. The weights may vary and eigenvalues may repeat. Assume no answer has a unique compatible reply at an opposite input. This is automatic if every physical effect trace is below one.

**Theorem.** A deterministic response exists if at most one entry vanishes in each $3\times4$ frame of physical directions. In particular this allows up to eight coordinate zeros on different rays and different axes. No restriction is placed on the $2\times2$ minors of the frames.

## Ratios and the allowed hits

Assume no deterministic response. Distinct directions never repeat on one side, by [Round 60](../../round60/four/PROOF.md). A hit means a zero amplitude. Each block has at most two hits per row and column. A full ray has all three coordinates nonzero. In each input there may be one exceptional ray with exactly two nonzero coordinates.

Write $a=F u$, $b=H v$ with $u,v$ real and $F,H$ the diagonal unitaries of the two inputs. Group inputs by their three phases modulo signs and a common scalar. Each group has a conjugation $z\mapsto F^2\bar z$ commuting with $G$. Therefore if the group occurs on both parties it has at most three inputs in total by the [Round 63 simultaneous reality test](../../round63/real/PROOF.md).

For a fixed input, called the center, let $t$ count opposite inputs of its own group. Thus $t\le2$. On the remaining blocks use the following conditions.

1. If the block has a double hit **or** any hit in the exceptional center slot, all its hits outside that slot lie in at most one opposing row. If there is no exceptional center slot, the conclusion concerns all its hits.
2. At most one of these remaining blocks has exactly three hits forming a path of length three, namely two hits in one row and two in one column sharing one entry.
3. If two opposite inputs belong to the same group different from the center's group, each full center slot has at most one hit across those two inputs combined.

To prove these conditions, put $\eta_k=\overline{F_{kk}}H_{kk}$. Hits satisfy the complex cancellation
$$
 \sum_{k=1}^3 S_{kk}\eta_k u_k v_k=0 .
$$
Different groups mean the three $\eta_k$ are not all equal modulo sign. If they are pairwise distinct modulo sign, no term can vanish in a hit. Removing one term would require a real ratio of the remaining phase factors or all three terms zero, and the latter is impossible since both supports have size at least two. The three real products $S_{kk}u_kv_k$ must lie on the unique real null line of the two real equations. Each full ray thus determines at most one partner in the block, so none of conditions 1 or 2 can be triggered there.

Otherwise the phases agree modulo sign on two coordinates and differ on the third, say $h$. Taking the imaginary part after rephasing gives $u_hv_h=0$, so every hit uses a ray missing coordinate $h$. This proves condition 1. In a three-hit path the two meeting lines of hits must be the exceptional row and exceptional column. Indeed the two hits on the row cannot both come from the only exceptional column, and likewise in reverse. Their intersection therefore matches two exceptional rays, both missing $h$. With one fixed, say $u$, the other has a prescribed ratio on the two remaining coordinates $i,j$,
$$
 \frac{b_i}{b_j}=-\frac{S_{jj}\bar a_j}{S_{ii}\bar a_i}.
$$
This determines the same physical ray even in another block. The missing coordinate is fixed by the center's exceptional ray. Distinctness on the opposite side proves condition 2.

For condition 3, in the coordinates of the two opposite inputs' group both frames have real representatives. A full center ray remains nonreal up to phase since the groups differ. The same holds after applying $S$, since it is diagonal positive in these coordinates. Two distinct real hits would determine a real perpendicular ray, a contradiction.

## Integer comparison

Use the [Round 63 local enumeration](../../round63/moment/PROOF.md#counting-all-sixteen-blocks), including the definitions of $B,V,P$ and the signed block charges. In particular $B$ counts words blocked at the center, $V$ counts co-hits from different opposing inputs, and $P$ is the number of words blocked by four distinct singleton masks, capped at six. Across all eight centers,
$$
 \sum B\ge512,\qquad \sum V\le192,\qquad \sum P\ge12 .
$$
Each signed block charge cancels its transpose. Write $J=1$ if $t<2$ and there are two opposing inputs in one group different from the center's, and zero otherwise.

The [checker](verify.cpp) verifies two inequalities of the form
$$
 d B \le v V -p P + c_t - jJ+\sum_x w(F_x).
$$
Here $F_x$ denotes the hit block with center slots in columns. The charges use the smaller of the canonical codes of the block and its transpose. Take the listed sign when the block code is smaller, its negative when greater, and zero on ties or unlisted codes.

| Case | $d$ | $v$ | $p$ | $c_0$ | $c_1$ | $c_2$ | $j$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 74 | 78 | 178 | 1914 | 2934 | 4572 | 0 |
| 2 | 30 | 14 | 99 | 1456 | 1932 | 2560 | 526 |

| Case | 0003 | 0016 | 0035 | 003c | 012c | 013c | 016a | 035a | 116a |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 213 | 49 | 54 | −1386 | −972 | −864 | −574 | −490 | −60 |
| 2 | 48 | −20 | −166 | −502 | −420 | −270 | −162 | −170 | 68 |

The verifier tries all choices of the exceptional center slot, including none, and all subsets of up to two opposing groups of rows designated as the center's own phase class. It discards choices violating conditions 1 or 2, then tests whether any two remaining groups meet condition 3. For the ordinary and paired alternatives separately, using the least feasible $t$ minimizes $c_t$. These are necessary tests, allowing all possibilities for the identities of other phase classes. The enumeration covers 16,728,011 eligible tables before this extra filtering.

At most two centers have $t=2$, each using three inputs in its own mixed group. If there is just one such center, at least one other center has $t=0$ because $\sum t$ is even. Thus when at most one center has $t=2$, case 1 implies
$$
 74\cdot512\le 192\cdot78-12\cdot178
 +\max(8c_1,c_0+6c_1+c_2)=36930<37888.
$$
If the two centers with $t=2$ are on the same side, they use all four opposite inputs, so the other two on their own side have $t=0$. Case 1 again gives a contradiction,
$$
 74\cdot512\le192\cdot78-12\cdot178+2c_0+4c_1+2c_2
 =37548<37888 .
$$
Finally, with one such center on each side, every other input has $J=1$. For example the two Alice inputs in the Bob center's class see the two Bob inputs in the Alice center's class, and so does the last Alice input since the latter class is already full. Exchange players for the remaining three. Case 2 gives
$$
 30\cdot512\le192\cdot14-12\cdot99+6(c_1-526)+2c_2
 =15056<15360 .
$$
This completes the exclusion. Run the local replay using the shell script [verify.sh](verify.sh) with a C++17 compiler. The earlier counting and real-input results are checked by the preceding round's [combined replay](../../round63/verify_all.sh).
