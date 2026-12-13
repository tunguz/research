# A continuous exclusion around equal effect traces

Assume four inputs per party, each with four distinct rank-one directions. The shared state and the measurement bases may be complex. **If all 32 effect traces lie in $[0.742,0.758]$, there is a deterministic response.** This includes the full equal-weight case at every state.

Assume otherwise. Use the [joint Schmidt coordinates](../../round61/joint/PROOF.md) with Alice conjugated, and put $S=G^{1/2}$, $D=3G$, $U=141/8000$, $R=0.188$. By the [purity comparison](../../round60/stronger/PROOF.md),
$$
 \operatorname{tr}(D-I)^2<3U,\qquad \|D-I\|_{\rm op}<R .
$$
All decimals are rational. Take any pair of inputs. Write $\alpha_i=\sqrt{t_i}a_i$ and $\beta_j=\sqrt{s_j}b_j$ for their weighted physical unit directions. The two column matrices are coisometries since the effects sum to identity. Their four-by-four Gram matrices are rank-three projections. Rephase the columns so these projections are
$$
 I-dd^*,\qquad I-ee^*,\qquad d_i=\sqrt{1-t_i},\quad e_j=\sqrt{1-s_j}.
$$
All $d_i^2,e_j^2$ lie in $[l,h]=[0.242,0.258]$. In either list any three vectors are independent since the unique relation has no zero entry. Thus any opposite answer hits at most two.

## At most one double hit in either direction

For distinct $i,k$, $c=|a_i^*a_k|$ lies between $l/(1-l)$ and $h/(1-h)$. The compression of $D$ to their span has eigenvalues $v\pm w$ satisfying $6(v-1)^2+2w^2\le3U$ by keeping the block and the remaining diagonal in the squared norm. Therefore $w/v\le\sqrt{3U/(2-U)}<\rho=0.1635$ by completing the square.

Let $c'$ be the absolute overlap between the normalized steered directions $Sa_i,Sa_k$. Then
$$
 0<c'\le\frac{c+\rho}{1+\rho c}<\frac{l}{l+h}.
$$
Indeed the unnormalized off-diagonal of the $D$-Gram matrix has modulus at least $vc-w>0$. Its two diagonal entries have mean at most $v+cw$, by pairing the traceless part of the compression with the sum of the two unit projectors, which has eigenvalues $1\pm c$. Their product is at most $(v+cw)^2$. The determinant is $(v^2-w^2)(1-c^2)$. Dividing it by the product proves the upper bound.

Map each unit steered ray isometrically into four coordinates by the rows $\beta_j^*$. A ray hitting two Bob slots has just two nonzero coordinates. They lie in $e^\perp$, so each has modulus at least $\sqrt{l/(l+h)}$. Two such distinct rays cannot use the same support since that support cuts $e^\perp$ in a line. Disjoint supports give overlap zero and a singleton intersection gives overlap at least $l/(l+h)$. Both are impossible for $c'$. Exchange parties for the column conclusion.

## The two remaining slots cannot be hit separately

Suppose row 0 hits columns 0 and 1, row 2 hits column 2 and row 3 hits column 3, after relabeling. We show that these four zeros alone contradict the state bound. Set
$$
 g=a_0^*G a_0,\quad a=3g-1,\quad p=Sa_0/\sqrt g,
 \quad H=G a_0/g-a_0 .
$$
The vector $H$ is perpendicular to $a_0$. The complementary two-dimensional block of $D-I$ has trace $-a$ and squared norm at least $a^2/2$. Counting both off-diagonal copies yields
$$
 \|H\|\le\frac{\sqrt{3U/2-3a^2/4}}{1+a}.
$$

With $K=\sqrt{1-e_2^2-e_3^2}$ and $r=e_3/e_2$, there is a unit $u\perp p$ such that
$$
 \frac{\beta_2}{p^*\beta_2}=p+K r^{-1}u,\qquad
 \frac{\beta_3}{p^*\beta_3}=p-K r u.
$$
Indeed the two coordinate probabilities of $p$ are $e_3^2/(e_2^2+e_3^2)$ and $e_2^2/(e_2^2+e_3^2)$, by the null relation. The perpendicular parts have the indicated lengths by the column norms. They cancel when averaged with those probabilities by completeness. Put $Z=Su/\sqrt g$. Then
$$
 Z\perp a_0,\qquad \|Z\|^2\ge(1-R)/(1+a).
$$

Let $L$ be the map from $a_0^\perp$ with rows $\alpha_2^*,\alpha_3^*$ restricted to that plane. Set $d'=(d_2,d_3)^T$, $P=d'/\|d'\|$, $Q=(d_3,-d_2)^T/\|d'\|$. From the physical Gram matrix,
$$
 LL^*=I-\frac{d'd'^*}{1-d_0^2},\qquad
 LL^* P=\gamma^2 P,\quad LL^*Q=Q,\qquad
 \gamma^2=\frac{d_1^2}{1-d_0^2}.
$$
Consequently $LH=\gamma h_1 P+h_2 Q$ with $|h_1|^2+|h_2|^2=\|H\|^2$. The two assumed zeros on columns 2 and 3 give the exact relation
$$
 K LZ=\operatorname{diag}(r,-1/r)
       \left((c_0-\gamma h_1)P-h_2 Q\right),\qquad
 c_0=\frac{d_0\|d'\|}{\sqrt{1-d_0^2}}.
$$
This follows by applying $S/\sqrt g$ to the two displayed ratios for $\beta$ and using $\alpha_i^*a_0=-d_i d_0/\sqrt{1-d_0^2}$.

In the $P,Q$ basis both diagonal entries of $\operatorname{diag}(r,-1/r)$ have absolute value at most $A$ and the off-diagonal is bounded by $B$, where
$$
 r_0=\sqrt{h/l},\quad A=\frac{h r_0-l/r_0}{l+h},\qquad B=\frac{r_0+1/r_0}2.
$$
For a diagonal entry use $(d_i^2r-d_j^2/r)/(d_i^2+d_j^2)$ and maximize in the ratio and in $r$. For the off-diagonal use $2d_2d_3\le d_2^2+d_3^2$. Put
$$
 X=\sqrt{2h^2/(1-h)}+\sqrt{h/(1-h)}\,|h_1|.
$$
Since $K^2\ge2l$ and $\gamma^2\ge l/(1-l)$, inverting $L$ now gives
$$
 \|Z\|^2\le
 \frac{(AX+B|h_2|)^2(1-l)/l+(BX+A|h_2|)^2}{2l}
 <\frac{1-R}{1+a}.
$$
The [exact checker](balanced.py) verifies the last strict inequality on 1,600 boxes in $a\in[-R,R]$ and $|h_1|/\|H\|\in[0,1]$, taking the fraction to be zero for $H=0$. Each subinterval uses the least possible absolute value of $a$ in the radical and the least $1+a$ in the upper bound on $\|H\|$. It bounds the two components separately and rounds square roots upward. This contradicts the lower bound on $\|Z\|$.

Five hits would now require one double row and three single rows. Each of the two remaining columns must be hit, since an empty column would require two double columns for five hits. Their hits are in different rows. This gives precisely the contradiction just proved. The block therefore satisfies all hypotheses of the [sparse-block exclusion](PROOF.md#the-second-exclusion-by-actual-word-sets). This finishes the proof.
