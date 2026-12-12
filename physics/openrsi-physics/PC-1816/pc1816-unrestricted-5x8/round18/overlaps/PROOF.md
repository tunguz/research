# An approximate repetition test and an angle restriction on type 5

## A third ray close to a repeated ray

In any five-basis configuration, let $r$ occur in two bases and $t$ occur in a third. If $|\langle r,t\rangle|\ge 993/1000$, then at $I/3$ some word survives every finite Bob POVM, independently of the last two bases. Here the threshold is an amplitude. This tests partial regions even for the sparsest types 1 and 2.

Fix outcomes $u,v$ from the last two bases. If a POVM excludes the word, group the effects against $r,t,u,v$ in four bins. Dilate the measurement by the isometry $V\psi=(\sqrt{E_i}\psi)_{i=1}^4$, and use the same symbols for its images of the states. Let $P$ be the projection onto the first two bins. Phase $t$ to make its overlap $s$ with $r$ nonnegative. For $s<1$ write $r=c z+d y$ and $t=c z-d y$ with $z,y$ orthonormal, $c^2=(1+s)/2$, $d^2=(1-s)/2$. Projecting onto the first bin kills $r$ and projecting onto the second kills $t$. Thus $\|Pz\|^2=(d/c)^2\|Py\|^2\le (1-s)/(1+s)$. The case $s=1$ has $Pz=0$, with $z=r$. Normalize $(I-P)z$ to get $z'$ at distance at most
$$
 \eta=\sqrt{2\left(1-\sqrt{2s/(1+s)}\right)}
$$
from $z$. Merging the first two bins supplies an exact three-outcome exclusion of $z',u,v$.

Write $a=|\langle z,u\rangle|$, $b=|\langle z,v\rangle|$ and $c_0=|\langle u,v\rangle|$, with $S=a^2+b^2+c_0^2+2abc_0$. Replacing $z$ by $z'$ changes $a,b$ by at most $\eta$. Since $a^2-(a-\eta)_+^2\le 2a\eta$ and $ab-(a-\eta)_+(b-\eta)_+\le(a+b)\eta$, the three-state exclusion inequality gives
$$
 S\le 1+2\eta(a+b)(1+c_0).
$$
Each word can have a different dilation. All three original overlaps and the bound on $\eta$ are computed before dilation, so the upper bounds can be averaged over words. [Three-state inequality and elementary proof](../transversals/PROOF.md)

At $I/3$, choose $u,v$ uniformly from their respective bases. Their mean projectors are $I/3$. In particular $\mathbb E a^2=\mathbb E b^2=\mathbb E c_0^2=1/3$, and $\mathbb E(abc_0)\ge 1/9$ by applying the triangle inequality to the complex triple product. Cauchy–Schwarz gives $\mathbb E(ac_0),\mathbb E(bc_0)\le1/3$. If all nine words were excluded, we would have
$$
  11/9\le1+4\eta(1/\sqrt3+1/3).
$$
At $s\ge993/1000$ one has $\eta<3/50$, contradicting this inequality. All ten census types have a repeated ray to which the test can be applied. The test by itself requires a geometric overlap condition in addition to the listed incidences. [Exact constants and census check](verify.py)

## Type 5 and the three rotations about central rays

Write its central basis as $a,b,c$. There is a basis through each of these three rays and one free basis $D$. Each of the former three bases rotates an orthonormal pair within a coordinate plane. Let $x_i\in[1/2,1]$ be the larger squared overlap between an axis of that plane and a ray of the rotated pair. It is the same for either coordinate axis in that plane.

For any two rotations, call the coordinate common to their planes $a$. Pick the central outcome $a$, repeat it in the basis through $a$, and pick the rays $p,q$ of the two rotations closest to $a$. Write $x=|\langle a,p\rangle|^2$, $y=|\langle a,q\rangle|^2$. The two supports intersect only on $a$, so $|\langle p,q\rangle|^2=xy$ for all phases.

For any fixed unit triple with squared overlaps $u,v,w$, suppose appending each ray of an orthonormal basis gives an excludable four-ray word at $I/3$. Round 6's four-state inequality gives $u+v+w+3\sqrt{uvw}\le3$. Indeed the sum of the three squared pairing products in that inequality, summed over the appended outcome, equals $u+v+w$. For each cross product, completeness and the triangle inequality give a sum at least $\sqrt{uvw}$. [Four-state theorem and exact certificate](../../round6/rigidity_c2/REPORT.md)

Applying the result to $a,p,q$ and $D$ forces **$x+y+4xy\le3$ for every pair of rotations**. One rotation with $x>5/6$ suffices to exclude the configuration for every choice of free basis, as do two rotations with $x,y\ge2/3$. The separate bound on overlaps between $D$ and the central basis is independent of this test. [Free-basis bound](../transversals/PROOF.md)
