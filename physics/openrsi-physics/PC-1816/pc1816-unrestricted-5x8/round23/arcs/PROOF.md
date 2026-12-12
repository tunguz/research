# Interval certificates for equatorial companion pairs

Let $u,v$ be the perpendicular repeated rays and let $w$ be their common perpendicular. In each of the four bases assume that the companion rays have equal squared overlap with the two coordinate rays of their plane. Their four azimuths are arbitrary. In $u^\perp$, let $\alpha_0\in[0,\pi/2]$ be the acute separation of the two *unoriented* equatorial Bloch axes. Let $\alpha_1$ be the corresponding separation in $v^\perp$. Write $t_k=100\tan(\alpha_k/4)$.

**Every configuration in this equatorial family excludes every shared state for every finite fifth Alice POVM and every finite collection of Bob measurements.** This also holds when the projectors in the four prescribed bases move by maximum matched operator distance $1/1000000$. The two occurrences of either repeated ray may split. Each certificate treats a closed rectangle in $t_0,t_1$ and its transpose. The replay requires their union to cover all 1,764 cells of the physical angle square. [Integer verifier](verify.py) · [Certificates](certificates/)

## Centering the angles and choosing words

Write $e_0=u,e_1=v,e_2=w$. In the two settings through $e_k$, the other pairs may be written as
$$
  e_{1-k}\ \pm\ e^{i\sigma\alpha_k/2}e_2,\qquad \sigma=-1,+1
$$
up to normalization. In each plane choose representatives of the two unoriented axes at their acute separation, interchange its two settings if needed, and remove the midpoint phase. Independent rephasings of $u,v$ relative to $w$ center the two planes simultaneously. Equal axes and perpendicular axes are included.

Each Hermitian matrix $H$ in a file carries a pair of modes, one for each plane. Mode 0 selects $e_k$ in both settings. Mode 1 selects the plus outcome in each. Mode 2 selects the plus outcome in the $\sigma=-1$ setting and the minus outcome in the $\sigma=+1$ setting. Each pair of modes is therefore a four-setting word. The words for different $H$ need not be the same.

## Why checking endpoints and a cross term certifies the interval

For outcome sign $s=\pm1$ in setting $\sigma$, a basis for the selected perpendicular plane has columns
$$
  100e_k,\qquad
  (100-i\sigma t_k)e_{1-k}-s(100+i\sigma t_k)e_2 .
$$
Indeed $(100+i\sigma t_k)/(100-i\sigma t_k)=e^{i\sigma\alpha_k/2}$. Tensor the two columns with $I_6$ on the left to obtain $Q(t_k)$ in the 18 coefficient coordinates. The columns remain independent throughout the interval. For anchor selections use a constant basis of $\mathbb C^6\otimes e_k^\perp$.

For $t=(1-z)a+zb$, $0\le z\le1$, $Q(t)$ is the same affine combination of $Q(a),Q(b)$. Hence $Q(t)^* H Q(t)$ is the sum of the endpoint forms times $(1-z)^2,z^2$ and the Hermitian cross term
$$
                 Q(a)^*H Q(b)+Q(b)^*H Q(a)
$$
times $z(1-z)$. The verifier checks strict positive definiteness of all three matrices using only Gaussian integers. This proves positivity on the full closed interval, including a one-point interval. The two slots are tested separately, so their independent parameters range over the whole rectangle.

## One moment shared by all words

Refine the fifth POVM into effects $\omega_b P_{x_b}$, where $\omega_b>0$ and $\sum_b\omega_bP_{x_b}=I$. Every exclusion for a coarse word also excludes its refinement. With $G$ the Alice marginal, form
$$
  T=\sum_b\omega_b P_{\bar x_b}\otimes P_{\bar x_b}\otimes G
    = E V E^*,\qquad \operatorname{tr}_1 T=I\otimes G.
$$
Here $E$ embeds the six unnormalized symmetric pair coordinates of the first two copies times the last qutrit. Its columns are $|a,b,j\rangle+|b,a,j\rangle$ if $a<b$, and $|a,a,j\rangle$ if $a=b$. For a viable configuration and each $H$ use its own selected word. Each fifth outcome gives a positive decomposition of $G$ on the perpendiculars of the selected rays, by grouping Bob's conditional operators. This decomposes $V\succeq0$ into positive pieces. A piece assigned to a prescribed slot has range in one of the checked column spaces above. One assigned to the fifth lies in $\ker CE$, with $C|a,b,j\rangle=\mathbf1_{a=j}|b\rangle$, because $x_b^*z=0$ on its support. The verifier also checks $H$ on a basis of this kernel. Thus $\operatorname{tr}(HV)\ge0$. The argument holds for mixed states and for a different excluding Bob setting for each word. [Second-moment construction](../pauli/PROOF.md)

Average over independent sign changes of $u,v$ and complex conjugation. The sign changes relabel the two companion outcomes in a plane. Conjugation exchanges the two centered settings in each plane. These operations preserve the centered family at the same parameters. For files with the swap flag, the two interval bounds must coincide. Then exchanging $u,v$ also keeps the parameters in the certified rectangle, including when their values differ. Apply each transformation to the *whole* strategy. In its centered labelling the modes of each matrix again give a word with the verified support restrictions. In particular, the transformed strategy may use different settings or outcomes in its original labelling. Averaging therefore preserves the inequalities $\operatorname{tr}(HV)\ge0$ even when a swap interchanges unequal parameter values.

Let $\mathcal A$ denote the indicated group average on the coefficient space. The verifier checks
$$
             \mathcal A\left(E^*(I\otimes M)E-\sum H\right)\succ0
$$
for the file's real symmetric $9\times9$ matrix $M$. Complex conjugation takes real parts. Sign averaging keeps entries with equal two-component characters $\mathbf1_{j=k}-\mathbf1_{a=k}-\mathbf1_{b=k}\pmod2$, $k=0,1$. The optional swap permutes the corresponding indices. Pairing the inequality with the averaged $V$ gives $\sum\operatorname{tr}(HV)\le\operatorname{tr}[M(I\otimes \bar G)]$. Here $\bar G$ denotes the *group-averaged marginal*. The signs eliminate its off-diagonal entries. With $m_j=\sum_i M_{3i+j,3i+j}$, the checker requires all $m_j<0$ if no swap is used. With the swap, the first two marginal populations agree, so $m_2<0$ and $m_0+m_1<0$ suffice. In either case the sum of the nonnegative word pairings has a strictly negative upper bound.

## Uniform perturbation of the four bases

Put $\delta=1/1000000$. In a configuration within maximum matched projector distance $\delta$ of a nominal point of a certificate, choose for every prescribed slot the actual ray matched to its nominal choice. In the coefficient space a unit vector $z$ of a positive piece supported in $\mathbb C^6\otimes (r')^\perp$ is within distance $\delta$ of its orthogonal projection $z_0$ onto $\mathbb C^6\otimes r^\perp$. Thus
$$
 z^*Hz\ \ge\ z_0^*Hz_0-2\delta\|H\|_{\rm op}
            \ \ge\ -2\delta\|H\|_{\rm op}.
$$
The fifth-slot piece still has nonnegative pairing. Summing over the spectral decompositions of all pieces for a single word costs at most $2\delta\|H\|_{\rm op}\operatorname{tr}V$, since their traces sum to $\operatorname{tr}V$. This estimate applies at each transformed configuration before averaging, even when different words are selected and repeated occurrences have split.

For each $H$ the verifier computes $R_H=\max_i\sum_j(|\operatorname{Re}H_{ij}|+|\operatorname{Im}H_{ij}|)\ge\|H\|_{\rm op}$. It proves the strengthened inequality
$$
  \mathcal A\left(E^*(I\otimes M)E-\sum H\right)
                   \succ 2\delta\left(\sum R_H\right) I .
$$
After pairing with the averaged $V$, this pays the total possible loss of all word pairings. The first-marginal upper bound is still strictly negative. The resulting contradiction is uniform over all certified rectangles, with no restriction on the fifth POVM.

## Replay and domain

Run `python3 -B verify.py` from this directory. The verifier derives all restriction matrices, tests each Hermitian form by fraction-free leading principal minors of its integer realification, and checks the required marginal vertices. It prints one line per file. Swapping the names of the repeated rays freely transposes any *already proved* rectangle, whether or not that symmetry was used inside its certificate.

The physical $t$ interval ends at $100(\sqrt2-1)$, strictly between 41 and 42. All certificate endpoints are integral in these units. The checker requires each of the $42^2$ unit cells intersecting the physical square to be contained in a rectangle or its transpose, including its boundary. The final line certifies full coverage and the common perturbation radius.
