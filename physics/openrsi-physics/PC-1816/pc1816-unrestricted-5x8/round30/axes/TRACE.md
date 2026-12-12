# Exact trace obstruction at high tilt

At trace-one spectrum $(5,6,10)/21$, let the repeated ray $v$ carry eigenvalue $5/21$. Let $p$ be the squared overlap of the other repeated ray $u$ with the high block eigenvector. Put $\beta=\sqrt{p/(1-p)}$. Every companion geometry, every finite fifth Alice POVM and any finite number of finite Bob POVMs are excluded throughout the closed interval $121/500\le\beta\le99/400$. In terms of $p$, the endpoints are $14641/264641$ and $9801/169801$. Exchanging the two repeated rays is permitted.

Rescale the marginal so that its eigenvalues on $v$ and the $(u,w)$ block are $85$ and $(102,170)$. Rephase to real positive coherence. On the coherent block take $H=N\cdot\sigma-tI$, with zero extension on $v$ and north pole at $w$. The repeated-ray selections are admissible if $0\le t\le N_z$, and the two coherent companion selections are admissible when $|N\cdot A|,|N\cdot B|\ge t$ for their unoriented Bloch axes $A,B$. Write $T=\mathrm{tr}(GH)$, $S=\mathrm{tr}(G^2H)$ and $D=85\cdot102\cdot170$. A necessary condition for fifth-setting completeness is $TS\le D(\|N\|^2-t^2)$ when $T<0$. The trace obstruction follows from summing the per-fifth-ray determinant inequalities. [Original derivation](../../round28/ceiling/PROOF.md) · [Round 29 axis construction](../../round29/spectrum/INTERIOR.md)

After rephasing, the block eigenaxis is $e=(2\beta,0,1-\beta^2)/(1+\beta^2)$. The two traces satisfy
$$
-T=272t-68N\cdot e,\qquad
-S=(102^2+170^2)t-(170^2-102^2)N\cdot e.
$$
The verifier bounds $N\cdot e$ above on each tilt interval. The derivative has the sign of $N_x(1-\beta^2)-2\beta N_z$, so the maximum is at a tested endpoint or at $\sqrt{N_x^2+N_z^2}$. The upper bound is rounded up to a multiple of $1/256$. For each of the archived 1,189 integer directions, it searches integer multiples of $1/4096$ for a threshold $t\le N_z$ where the lower bounds on $-T,-S$ are both positive and their product strictly exceeds $D(\|N\|^2-t^2)$.

An unoriented axis meets a positive face of the cube. For each of the six unordered positive face pairs, the verifier recursively quarters the larger patch. A pair closes when one direction passes both patches. For $t>0$, taking a common sign at the four raw cube corners and checking the squared bounds there suffices throughout a patch by linearity of the signed dot product and convexity of the norm. For $t=0$ every axis passes. All faces, corners, intervals and inequalities are closed except for the final strict trace contradiction. Run `python3 trace.py` from this directory. The verifier requires only Python's standard library. [Replay](trace.py) · [Integer directions](normals.json)

The exact replay closes 107,106 patch pairs on $[121/500,49/200]$ and 32,463 on $[49/200,99/400]$. The separate affine fifth-ray certificates cover the adjoining interval from $7/40$ through $121/500$. [Affine certificates and replay](COMBINED.md)
