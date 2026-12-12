# A projector neighbourhood of the two-angle rectangle

Consider nominal equatorial companion bases with perpendicular anchors and independent acute Bloch-axis separations $\alpha_0,\alpha_1$ satisfying
$$
   0\le 100\tan(\alpha_k/4)\le29 \qquad (k=0,1).
$$
After a common unitary alignment and relabelling, each measured projector in the first four bases may move from its nominal projector by operator distance at most **$1/15000$**. The two occurrences of a nominal repeated ray may move independently. Every shared state then has a surviving Alice word, for any finite fifth Alice POVM and any finite collection of Bob POVMs.

The [equatorial arc argument](../PROOF.md) assigns each of six Hermitian matrices $H$ a word across the first four settings. The [checker](verify.py) first replays the nominal arc certificate, including all fifth-slot contraction kernels, the averaged moment inequality and its two marginal endpoint signs. It then checks the selected prescribed-slot restrictions for $H-LI$, with $L=20000$. For a constant anchor slot this is a single restriction. For a moving companion slot it checks both endpoint matrices and their Hermitian cross term. The Bernstein expansion therefore gives expectation at least $L$ on every nominal unit vector in that slot's support throughout the closed interval. This lower bound is in the Euclidean norm on the 18 coefficient coordinates because the shift is made directly to $H$ before restriction. [Gaussian-integer payload](certificate.json.gz)

For a measured slot let $z$ be a unit vector in its coefficient support and $Q$ the orthogonal projector onto the matched nominal support. These supports are $\mathbb C^6$ tensored with the respective ray perpendiculars, so $\|z-Qz\|\le\delta=1/15000$. The maximum over all six matrices of the largest row sum of the absolute real and imaginary parts is $D=127313673$. Hermiticity gives $\|H\|_{\rm op}\le D$. Hence
$$
 z^*Hz\ge (Qz)^*H(Qz)-2D\delta
         \ge L(1-\delta^2)-2D\delta>0 .
$$
The last inequality is an integer check. The fifth-slot contraction remains exact because the tensor moment uses the measured fifth setting.

Center the two nominal azimuth pairs by independent anchor rephasings as in the arc proof. The perturbation bound holds in those coordinates. Under either anchor sign change, complex conjugation, or the swap of anchors, the entire measured configuration stays within the same radius of the transformed nominal one. Sign changes may exchange companion outcomes, conjugation may exchange the two settings of each pair, and the swap can exchange unequal angles. The square contains both angle orderings. For each transformed configuration choose the word according to its matched nominal labels. Each prescribed-slot pairing is nonnegative by the bound above, and the fifth-slot pairing is nonnegative by its exact kernel restriction. Averaging these inequalities now gives the same contradiction with the marginal endpoint signs as in the nominal proof.

Run the local verifier with Python 3 and the standard library.

    python3 -B verify.py
