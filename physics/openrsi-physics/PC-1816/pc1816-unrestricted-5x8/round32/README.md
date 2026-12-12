# Round 32 — Neither perpendicular repeated ray need be an eigenvector

**The full case is still open.** At Alice marginal spectrum $(5,6,10)/21$ the new exclusions hold for every choice of the four complex companion bases, any finite fifth Alice POVM and any finite family of finite Bob POVMs, including eight. Mixed and pure states are both covered. No eigenvector assumption on either repeated ray is needed.

Let $u,v$ be the perpendicular repeated rays in the first four bases, $w$ their common perpendicular, and $a,b$ unit eigenvectors of the marginal for $10/21,6/21$. Write
$$
 C=|w^*a|^2,\qquad R=\max(|u^*a|^2,|v^*a|^2),\qquad Z=|w^*b|^2.
$$
Any surviving strategy must satisfy **all** of
$$
 \boxed{\frac{33}{40}<C<\frac{2491}{2500},\qquad
 R<\frac9{100},\qquad C>\frac9{10}\ \text{or}\ Z>\frac1{10000}.}
$$
There are further joint restrictions on the two couplings to $w$ below. The inequalities are necessary only. They do not show viability anywhere.

## How the exclusions fit together

| Domain excluded | Reason |
|---|---|
| $0\le C\le3/4$ | The largest eigenvalue of a compression bounds the unknown middle eigenvector. The [trace proof](structure/PROOF.md) covers 28,890 closed pairs of companion-axis patches. |
| $3/4\le C\le33/40$ | The projection of each transformed fifth outcome into a companion plane still has a pure qubit direction when nonzero. The [pointwise proof](qubit/PROOF.md) uses completeness to exclude the entire ensemble. |
| $R\ge9/100$ | Above $C=33/40$, five more [qubit intervals](qubit/PROOF.md) reach $C=91/100$, the largest possible value if $R\ge9/100$. |
| $C\le9/10$ and $Z\le1/10000$ | Thirteen [middle-eigenray rectangles](qubit/PROOF.md#using-the-middle-eigenray) cover what the preceding tests leave here. |
| $2491/2500\le C\le1$ | The [paired-plane proof](joint/PROOF.md) combines two local forms by prescribing both Schur complements of one three-dimensional witness. |
| $1399/1400\le C\le1$ | A separate [two-plane conic proof](near/PROOF.md) confirms this smaller band using 46 rational separators. |

### Additional coupling restrictions

Put $G=21\rho_A$ and $h_i=|G_{iw}|$ for $i$ running over the two repeated rays. For $C\ge41/50$, take the Schur complement of the $ww$ entry of $G-5I$. Label the smaller diagonal share of its trace $p$, and order the couplings $h_1,h_2$ in the same order. This ordering can differ from the one used to define $R$.

Whenever $h_1,h_2\le1/2$, a survivor must have
$$
 h_1<11/40,\qquad h_2>3/10,\qquad h_2-h_1>7/40,\qquad 1/20<p<2/5.
$$
This chart includes **every** eigenbasis with $C\ge99/100$. The [exact complement calculation](joint/verify.py) gives [155 residual boxes](joint/residual.txt) in the order $h_1,h_2,p$ with endpoints in units of $1/10000$. Those boxes describe only this chart and include some already excluded boundaries. The [1,573 certified boxes](joint/cells.txt) are closed. Their proof checks 100,169,454 pairs of axis patches and 109,844,710 combinations of local forms.

## A specific next test

At $a=(1,1,\sqrt{38})/\sqrt{40}$ and $b=(1,-1,0)/\sqrt2$ in the $(u,v,w)$ frame, $C=19/20$, $R=1/40$ and $Z=0$. Both couplings are $\sqrt{38}/8>1/2$. Neither repeated ray is an eigenvector. This marginal lies outside the new certified sets. A useful next test would combine both projected fifth-outcome bounds on **the same** ray at this marginal. The current qubit argument uses one projection at a time, while the paired witnesses first sum over the fifth measurement. A successful test here would address a gap between those methods. This example supplies no game or viability certificate.

## Replay

From the project directory run

```sh
bash round32/verify_all.sh
```

The [driver](verify_all.sh) checks the SHA-256 manifest and all four proofs. It needs standard-library Python 3 and a C++17 compiler supporting signed 128-bit integers. Set `PYTHON`, `CXX` or `JOBS` to change the interpreter, compiler or number of parallel joint-verifier processes. No solver or network access is needed. All acceptance tests are exact. Floating-point proposals in the qubit code are rechecked with integers.

[Lower-band verifier](structure/verify.py) · [Qubit verifier](qubit/verify.cpp) · [Paired-plane verifier](joint/verify.cpp) · [Conic verifier](near/verify.py) · [Previous eigenvector cases](../round31/README.md)
