# From the positive terminal packets to the restart polynomial

[terminal.py](terminal.py) uses the Python standard library. Its only numerical inputs are raw positive clock packets, the signed transfer and path data, and a digest of the upstream signed node identities. A full check compares those identities directly with the rebuilt signed node and phase extension streams. Neither the trapping solver nor its schedules or outputs enter this calculation.

## Matching the signed calculation

Each of the 47 groups has a positive phase coordinate in $[0,1]$. The group endpoints in the original phase variable are read from the pinned signed reset transfer. Adjacent closed groups must meet exactly and cover $[7/32,22]$. The same transfer provides a proposed launch size. It must fit the budget consumed by every signed positive path of that group. The code checks all 288 positive path summaries, including their terminal bounds. In these comparisons it encloses both the written decimal and its binary64 interpretation.

The number of suffix slabs comes from the consecutive clock files at the first phase node. If the final slab has the additional half-step nodes, the group splits into two patches at $1/2$. In total there are 66 patches and 575 different node packets, with the common endpoint of two patches used twice. From the first and last phase nodes, the code proposes the two speed numerators with denominator $2^{24}$. It uses the axial density jet to obtain a candidate by rounding $1000\cdot 2^{24}L_t/L_y$ at the center of the last slab and the radial axis. This inference is only a way to propose integers. The exact speed identities are verified separately.

For every last-slab packet the canonical identity contains

- group number and count of suffix slabs,
- phase ordinal and number of patches,
- rational speed as a reduced fraction string,
- SHA-256 of the uncompressed node bytes.

The list is ordered by group and phase, encoded in compact JSON and hashed. The expected digest is `4d71c76ea53d96f77d5fa8a06337fdfaed450af9358bd3194db142681c75b203`. This digest can be reproduced without reading the terminal polynomials by passing the proposal schedule and the rebuilt upstream streams to `verify_sequences` and `identity_digest`. The full `bind` check verifies the signed receipt and stream hashes, reads every positive suffix identity, checks slab denominator 500 and exact affine speed, and compares the ordered node lists with each nine-node extension. It requires monotone patch refinement and consumes the entire positive suffix cover. The raw terminal packets must give exactly the same ordered identities. At extraction, the compressed SHA-256 checks also guard against changes between discovery and use.

The upstream analytical assumption is that, on the whole closed patch and label interval, the true density $L$ is positive, and the signed bounds apply to the **same** terminal proposal $(L_p,M_p)$,

$$
|\log(L/L_p)| < 277/10^6, \qquad |M-M_p| < 262/10^6.
$$

These inequalities are taken from the signed continuum transfer. Checking the identity of the data and the reported upper bounds does not itself establish the continuum transfer.

## Exact phase restriction

The first two arrays in each packet give $L_p,M_p$ at that phase node. Sum the coefficients in the time power variable at $+1$, extend missing radial degrees by zero through degree 192, and retain scale $2^{-104}$. The radial basis is $T_k(2y-1)$.

Let $m$ be the number of patches and let $[j/d,(j+1)/d]$ be a closed leaf in group phase $\omega$. Define $p=\lfloor mj/d\rfloor$ and check $m(j+1)\le(p+1)d$. In local leaf coordinates $\lambda=2d\omega-2j-1$ the patch interpolation nodes are the integers $0,\ldots,8$ in the variable

$$
t=8(m\omega-p)=(a+b\lambda)/d, \qquad a=4m(2j+1)-8pd,\quad b=4m .
$$

For a patch sample vector $(c_0,\ldots,c_8)$ of integer coefficients, the polynomial restricted to the leaf is exactly

$$
\frac{1}{2^{104}8!d^8}
\sum_{i=0}^8 c_i (-1)^i {8\choose i}
\prod_{k\ne i}(a-kd+b\lambda).
$$

The columns are obtained with integer polynomial products. Before any use of the restriction map the program checks the full coefficient vector of the image of each monomial $i^s$, $0\le s\le8$, against $8!d^{8-s}(a+b\lambda)^s$. This verifies the map on a basis. All dot products are exact integers.

For each rational coefficient the initial binary64 candidate is compared to the rational by integer cross multiplication. If it is inexact, the adjacent double on the other side is obtained and its required inequality is verified the same way. Thus a poor approximation cannot silently become a bound. The resulting 55,584-byte little-endian packet lists the lower and upper doubles for each field, then each ascending phase power, then each ascending radial degree. No rounded coefficient enters the density calculation below.

## Exact integral for the physical radius

For a time-face density, use the moments $\int_0^1T_k(2y-1)\,dy$ equal to zero for odd $k$, and $1/(1-k^2)$ for even $k$, obtained by the substitution $2y-1=\cos\theta$. A common integer denominator suffices. Integration in $y$ commutes with the linear restriction above. Write the resulting degree-eight integral polynomial in $u=(1+\lambda)/2$ as $\sum c_i u^i$. Its degree-eight Bernstein ordinates are

$$
b_k=\sum_{i=0}^k c_i {k\choose i}/{8\choose i}.
$$

This identity follows by expanding $u^i(u+(1-u))^{8-i}$. The nonnegative Bernstein basis sums to one, so the minimum ordinate bounds the integral from below at every phase, including both endpoints. The code requires this minimum to be positive. Since $L\ge L_p e^{-277/10^6}$ pointwise and $e^{-z}\ge1-z$, the returned lower bound on the true density integral is $(1-277/10^6)\min_k b_k$.

## Tests

Run these commands from the repository root. The second command uses a rebuilt signed tree. The last argument can name a build outside the checkout.

```sh
python3 -B -S review/trapping-independent/test_terminal.py -v
python3 -B -S review/trapping-independent/test_terminal.py -v \
    --clock tmp/stage4-clock --stage4 tmp/new-review/stage4
```

The six synthetic tests check every coefficient emitted for two exact non-dyadic restrictions, the Chebyshev moment and linear density formulas, binary conversion, seam rejection, packet tampering and nonpositive density. The raw mode additionally evaluates the Lagrange interpolation independently at 264 rational phase points across all 66 patches. At each point it checks six radial modes of each field against the emitted interval polynomial and compares the density lower bound with the directly evaluated integral. These finite tests supplement the exact polynomial identities and whole-leaf inequalities.
