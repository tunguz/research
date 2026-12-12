# Closed upper intervals for the pure fifth-ray test

Suppose the two repeated rays $u,v$ of a perpendicular type-3 profile are orthogonal, $v$ is an eigenvector of the marginal with eigenvalue $5/21$, and the other two eigenvalues are $6/21,10/21$. Let $p$ be the squared overlap of $u$ with the $10/21$ eigenvector, and write $\beta=\sqrt{p/(1-p)}$. The interval $7/40\le\beta\le121/500$ is excluded for every companion geometry, every finite fifth POVM and any number of finite Bob POVMs. Its lower endpoint is $p=49/1649$. The summed trace certificate continues the interval to $\beta=99/400$. [Summed trace proof and replay](TRACE.md)

A planar witness is specified by integers $(n_x,n_y,n_z,t)$ and represents $n\cdot\sigma-tI$ on $(u,w)$, extended by zero on $v$. Rephasing the other repeated ray makes the marginal coherence real and nonnegative, while the companion axes can still be arbitrary complex qubit axes. The verifier checks $0\le t\le n_z$ and $t^2<\|n\|^2$. Three kinds of certificate are used.

- A `trace` record uses a single matrix. On the whole tilt interval the verifier checks strict violation of the summed fifth-outcome trace inequality using the spectral trace formulas. [Trace formulas](TRACE.md)
- An `H` record with one matrix and no dual uses the strict scalar bound on the mean fifth outcome.
- A record with `H` and `dual` gives several matrices and a common affine function of the fifth-ray Bloch vector. On the entire tilt interval, rational bounds enclose their scalar and vector coefficients. Intersect the associated affine failure halfspaces with the closed unit cube. The exact vertex test requires that every feasible vertex have squared norm strictly below one. This proves that at each pure fifth outcome one of the witnesses strictly improves the prescribed affine bound. Its mean contradicts POVM completeness. [Fifth-ray inequality, affine bound and polytope proof](../disks/FIFTH.md) · [Rational coefficient and vertex verifier](../disks/fifth.py)

It remains to show that every older geometry supports an entire certificate at once. Each witness has a permissible old-axis patch when $|n\cdot A|\ge t$ everywhere on that patch. For $t>0$, the verifier uses a common sign and squared dot products at the four cube-face corners. Convexity of the norm gives the same bound throughout the closed patch. An entire record is permissible on two patches if **all** its witnesses are permissible on **both** patches. Different witnesses may choose different words in the same geometry. The code visits all six unordered pairs of positive cube faces, quarters the larger patch if needed, and reports failure if any pair reaches the depth limit without a certificate. The two clean companion axes are arbitrary because each word selects $u$ in their two bases.

| Closed $\beta$ interval | Verified records | Closed pairs of coherent companion-axis patches |
| --- | ---: | ---: |
| $[7/40,1/5]$ | 5,923 | 29,436 |
| $[1/5,9/40]$ | 3,192 | 13,074 |
| $[9/40,121/500]$ | 1,365 | 6,207 |
| Total | 10,480 | 48,717 |

Run `python3 combined.py` in this directory with a C++17 compiler that supports signed 128-bit integers (Clang or GCC). Python validates the marginal and pure-state certificate for each archived record. The C++ checker receives only validated lists of integer matrices and checks the complete two-axis cover. Input magnitudes are bounded before products are formed. All decisions use exact arithmetic. The three archives are ordinary gzip-compressed JSON arrays. [Replay](combined.py) · [Old-axis cover](cover.cpp) · [Lower archive](cover_1750_2000.json.gz) · [Middle archive](cover_2000_2250.json.gz) · [Upper archive](cover_2250_2420.json.gz)
