# Double hits and a common marginal

At 4×4 with four distinct answers at every input, assume no deterministic response exists. A hit is a joint zero. A block is the four-by-four table at one input pair. A forced reply is a row or column of three hits.

**Without forced replies**, count the following across the sixteen blocks.

* $K$ counts blocks containing a row or column with two hits.
* $D$ counts all such rows and columns, counting each separately.
* $L$ counts blocks with at least five hits, two rows with two hits each, or two columns with two hits each. These violate the [Round 62 sparse conditions](../../round62/coupled/PROOF.md#the-second-exclusion-by-actual-word-sets).

Then
$$
 \boxed{K\ge7,\qquad D\ge26,\qquad
 L\le5\ \Longrightarrow\ K\ge8,\ D\ge27,\qquad
 L\le3\ \Longrightarrow\ K\ge9.}
$$

A consequence for the complex amplitudes follows below. In particular, consider a common Schmidt eigenbasis and an independent diagonal unitary applied to each of eight arbitrary real frames. With no forced replies, **a deterministic response exists** if any of the following conditions holds.

* All physical directions have three nonzero coordinates in that eigenbasis.
* On just one side all physical directions have full coordinate support and altogether at most two $2\times2$ coordinate minors vanish across its four frames. The other side may have arbitrary coordinate zeros.
* Only one fixed coordinate needs an adjustable phase at the eight inputs. In this case arbitrary coordinate zeros are allowed.

The proof permits repeated eigenvalues and unequal effect traces. If all traces are strictly below one, the assumption on forced replies holds automatically.

## Counting all sixteen blocks

Fix a Bob input. Each of the sixteen Alice answers has a mask consisting of the Bob slots it hits. Group these masks by Alice input. Hits at any two slots determine a unique steered ray. By [Round 60](../../round60/four/PROOF.md) no direction repeats, so a slot pair occurs in at most one mask. All masks have size at most two by the no-forced-reply hypothesis. Likewise, at most two masks per group hit any one slot. Each slot has at least two hits in all by [Round 61](../../round61/slots/FILTER.md).

Let $B$ count Alice words blocked by this Bob input. They choose one mask from each group with union all four slots. Count separately the words choosing four different singleton masks and let $P$ be this count capped at six. For each Bob slot $j$, let $h_{xj}$ be its number of hits from Alice input $x$. Use
$$
 V=\sum_j\sum_{x<x'} h_{xj} h_{x'j}.
$$
Sum over the four Bob inputs. As in the [Round 62 count](../../round62/count/PROOF.md), each $B>0$, $\sum B\ge256$ and $\sum P\ge6$. Also $\sum V\le96$ since each pair of answers from different Alice inputs can share at most one hit anywhere. The same bounds apply in reverse. Over all eight central measurements the sums of the local contributions $k,\ell,d$ to $K,L,D$ are $2K,2L,2D$.

The [integer checker](verify.cpp) verifies five inequalities
$$
 100B\le c+vV+ak+b\ell+fd+gP+\sum_{x=1}^4 w(F_x).
$$
Here $F_x$ is the hit block from group $x$ to the four central slots. The first six numbers in each row of the checker’s coefficient table are $c,v,a,b,f,g$. The other nine are signed block charges under the same [canonical block convention](../../round62/coupled/PROOF.md#how-often-must-intersections-be-empty). Compute the least 16-bit code over all row and column permutations, with each row encoded by its four hit bits. Compare the codes of $F$ and $F^T$. Use the charge indexed by the smaller code, with a minus sign if the transpose is smaller, and zero for ties or unlisted codes. Thus $w(F)+w(F^T)=0$ exactly. The first inequality has no charges and reads $25B\le38V+484k-52$.

The local enumeration uses the [Round 62 generator](../../round62/count/systems.hpp) and its [completeness argument](../../round62/count/PROOF.md#local-enumeration-and-the-first-bounds). It enumerates the double masks without reusing a slot pair, assigns them to groups, then fills the remaining positions of each group with all multisets of singletons and empty padding. Permuting the central slots, ordering groups or ordering answers within a group preserves all terms. To compute $B$, tabulate the number of choices on the first two groups covering each required subset and look up what the last two choices leave uncovered. For $P$, separately tabulate the choices of disjoint singletons. There are 16,728,011 eligible tables with residual symmetry duplicates. Every inequality has minimum slack zero.

Summing all eight inequalities of one kind cancels the charges and gives
$$
 51200\le 8c+192v+2(aK+bL+fD)+12g,
$$
since $v,a,b,f\ge0$ and $g\le0$. The following integer upper bounds on the right side give the contradictions.

| Assumed limits | Upper bound |
|---|---:|
| $K\le6$ | 50,752 |
| $D\le25$ | 50,464 |
| $K\le7,\ L\le5$ | 50,570 |
| $K\le8,\ L\le3$ | 50,090 |
| $D\le26,\ L\le5$ | 51,036 |

## What the double hits force across different real bases

Use the [common amplitude representation](../../round61/joint/PROOF.md) with Alice conjugated. A hit between physical rays $a,b$ means $a^*Sb=0$ where $S=G^{1/2}$ is the **same** positive invertible matrix throughout. Continue to assume there are no forced replies. For example this holds if every physical effect has trace below one. Indeed if three slots are hit, they lie in a plane, so completeness on its normal requires a unit effect at the fourth slot.

Assume for each measurement there is an orthonormal basis making that measurement and $G$ real. Each basis defines an antiunitary conjugation $C$ which commutes with $S$. Each physical ray of the input is fixed projectively. If several conjugations work for an input, choose one and keep it fixed throughout.

Group the eight inputs by their conjugation up to scalar. A group containing inputs of both sides has at most two inputs on one side and one on the other by the [simultaneous real-measurement exclusion](../real/PROOF.md). Such groups account for at most five same-group blocks. Indeed a mixed group of size two contributes one block and one of size three contributes two, giving at most $\lfloor 2\cdot8/3\rfloor=5$ even if some inputs belong to no mixed group. Hence **at least two different-group blocks contain double hits**.

Take a double hit in one such block, say $a$ hits $b_1,b_2$. Let $C$ be the conjugation for $a$ and $E$ that for the two $b$ slots. The steered ray $Sa$ is the unique normal to the two $b$ slots. Therefore $E$ fixes it projectively. As $S$ commutes with $E$ and is invertible, $E$ fixes $a$ projectively too. In particular $a$ is an eigenvector of the nonscalar unitary $U=CE$, which commutes with $G$.

If that eigenvalue is simple then $a$ is a $G$-eigenray. Otherwise its eigenspace is a plane $H$, whose perpendicular axis $e$ is a $G$-eigenray. Now $a\perp e$ and $Sa\perp e$. Consequently **the pair $b_1,b_2$ spans a plane containing $e$**. The same alternatives hold with players exchanged. When $G$ has simple spectrum either alternative forces a vanishing Schmidt coordinate in some physical answer.

## Independent phase choices in Schmidt coordinates

For measurements obtained by applying independent diagonal unitary matrices to real frames in a single Schmidt eigenbasis, choose their corresponding conjugations explicitly. With $F$ an input's diagonal unitary, its conjugation is $v\mapsto F^2\bar v$. Every product $U$ above is then diagonal regardless of repeated eigenvalues of $G$. At each double hit between different groups the answer $a$ is an eigenvector of a nonscalar diagonal matrix, and so has at least one zero coordinate. Thus full coordinate support suffices for the first exclusion.

For the second exclusion, call the side with full coordinate support Alice. A double hit in a different-group block must be made by a Bob answer $b$ hitting two Alice answers. It cannot lie on a coordinate axis since then it could hit no Alice answer. It therefore has exactly two nonzero coordinates. The two hit Alice directions span $(Sb)^\perp$, which contains the remaining coordinate axis. This makes the two-by-two minor on the two supported coordinates vanish. Equivalently only the two indicated amplitude terms are available for cancellation, and simultaneous cancellation at both Alice directions requires proportional coefficient pairs.

These vanishing minors are distinct, since no pair of Alice answers can be hit by two Bob answers. There must be **at least three vanishing minors**. Otherwise the two required different-group blocks use one each, leaving at most one double per different-group block. Every such block then has at most four hits, as no Alice answer can hit two Bob slots in it. Thus $L\le5$ and the stronger count $K\ge8$ applies. This requires at least three different-group blocks with double hits, a contradiction.

For the third exclusion let $e$ be the common axis whose phase may vary. Each frame is real in a basis with just that coordinate rephased by $e^{i\theta}$. Equal phases modulo $\pi$ define a group. Select only answers whose component on $e$ is nonzero. Each input has such answers by completeness. Answers from different groups are automatically compatible, since the imaginary part of their amplitude is the product of nonzero real factors and the sine of their phase difference.

It remains to choose compatible answers inside each group. For a mixed group, at least one player has only one input in it by the [real-measurement bound](../real/PROOF.md). Pick any allowed answer $a$ there. At each of the other player's inputs, some compatible $b$ has nonzero component on $e$. Indeed completeness gives
$$
 0\ne e^*Sa=\sum_b s_b(e^*b)(b^*Sa)
$$
because $e$ is an eigenaxis of $S$ with positive eigenvalue. This works in either direction. The choices are independent across the groups, giving a deterministic response.

## A stronger count when invariant planes are absent

Suppose also that no answer is a $G$-eigenray and that no two answers in the same input span a $G$-invariant plane. Then **at least three different-group blocks have double hits**, and at least three distinct same-input pairs span planes containing eigenaxes of $G$.

It suffices to check that every different-group block satisfies the sparse conditions. Without double hits this is automatic. Otherwise the preceding argument gives the plane $H$ and axis $e$ for this pair of conjugations. Since $CUC=U^{-1}$, antilinearity implies that $C$ preserves each eigenspace of $U$, and so does $E$. Adjust the scalar of $E$ so that $U$ acts as the identity on $H$. Now $C,E$ agree on the plane. Choose $C$-real orthonormal axes there and a $C$-real unit vector on $e$. In these coordinates, $C$-real vectors are ordinary real vectors and $E$-real vectors have the form $(z_1,z_2,\eta z_3)$ for real $z_j$ and a fixed nonreal unit scalar $\eta$. This follows because $E$ and $C$ differ on the remaining axis. The matrix $S$ is real and preserves the plane and the axis, with strictly positive eigenvalue on the latter. The imaginary part of $a^*Sb$ can therefore vanish only if **at least one answer lies in $H$**.

There is at most one such answer per input by absence of invariant planes spanned by two answers. All hits in this block thus lie in at most one row and one column. Each has at most two hits, so the block meets the sparse conditions. We get $L\le5$ and hence $K\ge8$, leaving at least three different-group blocks. The pairs they supply cannot repeat by the unique-normal rule on both sides.

## Replay

Run `sh round63/moment/verify.sh` from the project directory with a C++17 compiler. The program checks the five counting inequalities and the integer contradictions. The arguments about conjugations use these inequalities together with the [real-measurement proof](../real/PROOF.md) and elementary linear algebra.
