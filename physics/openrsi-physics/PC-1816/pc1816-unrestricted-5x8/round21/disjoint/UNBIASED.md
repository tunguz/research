# Closing the mutually unbiased companion sector for every free basis

In $v^\perp$ form three qubit bases: the two companion pairs through $v$, and the pair consisting of the normalized projection of $u$ and its perpendicular ray. Suppose these bases are pairwise mutually unbiased, so all squared overlaps between different pairs are $1/2$. Then **the full range of $p$ is excluded for any fifth basis**, throughout $\|G-I/3\|_{\rm op}+2\delta\le1/150000$. The companion pairs through $u$ have arbitrary complex rotations. The result also holds with $u,v$ exchanged. Round 20 instead handled a sector requiring the fifth basis itself to be unbiased to a specified qutrit basis. [Low-overlap theorem](PROOF.md) · [Round 20 fifth-basis sector](../../round20/disjoint/FOURIER.md)

Use the coordinate frame and slope of the low-overlap proof. In this sector the two companion pairs can be taken as $(1,1,0),(-1,1,0)$ and $(1,i,0),(i,1,0)$ without normalization. Indeed each companion has two coordinates of equal magnitude, and the difference of the pair phases must be $\pi/2$ modulo $\pi$. The unnormalized repeated ray is $(1,0,s)$, and $v=(0,0,1)$. The previous upper bound excludes $p\ge1/8$ on the claimed region; if $p<1/8$, $s<1/\sqrt7<0.38$. Our general low-overlap theorem covers $s\le0.27$. It suffices to cover $0.27\le s\le0.38$. [Upper bound and three-ray transfer](../../round20/disjoint/PROOF.md)

## One outcome of the free basis

Choose a fifth outcome $x$ of squared overlap at least $1/3$ with $u$, which is possible by completeness. Scale its representative to
\[
            x=(1-st,y,s+t),\qquad N=\|x\|^2=(1+s^2)(1+|t|^2)+|y|^2 .
\]
The overlap with $u$ implies $N\le3(1+s^2)$. In particular $|t|^2\le2$, $|y|<2$. All fixed companion bases are invariant as sets under conjugation, so it suffices to take $\operatorname{Im}t\ge0$, putting both components of $t$ in absolute value at most $3/2$.

At this $x$ the shortened word $(u,v,x)$ obeys the three-ray bound with slack $f\le1/2000$. Substituting its overlap squares $p=s^2/(1+s^2)$, $(1+s^2)/N$, and $|s+t|^2/N$, the necessary inequality is
\[
 (1+s^2)\big[1+s^2+|s+t|^2+2s|s+t|\big]\le
          N\big[1+(1+s^2)/2000\big].
\]

The selector for the other words uses the same 18 forms as the first chart. For each $H=U(s)MU(s)^*$ put $h=\operatorname{tr} H$ and $d=6K/50000$, where $K$ is the maximum absolute row sum of $H(1)$, counting a complex entry by the sum of its absolute real and imaginary parts. Since $H(s)$ is obtained by diagonal contraction, $\|H(s)\|_1\le3K$ and $|h|\le3K$. Keep forms with $h+d<0$ on the entire slope interval being verified. With $\eta\le1/50000$, the argument from the first chart gives $\lambda_{\min}(H|_{x^\perp})\le h+d$ if the word is excludable. Its larger compression eigenvalue is nonnegative, hence
\[
          x^*\big[ H^2+dH+(\sigma_2(H)+hd+d^2) I\big]x\le0,
 \qquad \sigma_2(H)=\tfrac12(h^2-\operatorname{tr}H^2).
\]
The bracket is the adjugate of $H-(h+d)I$. This test uses the actual free word through $x$, allowing its compressed marginal to differ from the other words' matrices.

## The remaining phase and the exact replay

Write $x=W(s)(1,y,t)^T$ using the displayed coordinate formula, and let $Q$ be the matrix in brackets conjugated by $W(s)$, namely $Q=W(s)^*[\cdots]W(s)$. The rotation $\operatorname{diag}(1,i,1)$ cycles the four companion rays, possibly exchanging their settings, while keeping $u,v$ fixed. Thus any excluding system must obey the quadratic inequality for all four replacements $y\mapsto i^j y$. For $t=t_r+i t_i$, their largest quadratic value is bounded below by
\[
 Q_{00}+Q_{11}|y|^2+Q_{22}|t|^2+2\operatorname{Re}(Q_{02}t)
      +\sqrt2 |y|\,|\overline{Q_{01}}+Q_{12}t|.
\]
Indeed one of four quarter turns of a complex scalar has real part at least its modulus divided by $\sqrt2$. Strict positivity rules out the geometry without fixing $\arg y$.

Each entry of $Q$ is a polynomial of degree at most six in $s$. For each of 32 equal slope intervals the verifier computes the exact degree-six Bernstein controls by evaluation at seven equally spaced rational points and rational matrix inversion. The trace of $H(s)$ is affine in $s^2$, so its upper bound occurs at an endpoint. It encloses the real and imaginary matrix entries by their Bernstein controls and rounds outwards after a common positive rescaling. Integer interval arithmetic and integer square roots then test the necessary inequalities on $(|y|,t_r,t_i)$. All **16,319** closed boxes are excluded. The chart includes $y=0$, real $t$, the cap boundary, and both slope limits. [Exact verifier](unbiased.py)

Replay with `python3 -B round21/disjoint/unbiased.py` from the project directory.
