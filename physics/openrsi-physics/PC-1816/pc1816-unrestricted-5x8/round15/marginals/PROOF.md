# Bounds on all viable marginals at the positive-sheet point

Fix the positive phase sheet and the half-angle parameters $(9/25,11/50,8/25,1/32)$. Let $G$ be a positive semidefinite Hermitian matrix of trace one for which each of the 729 words admits its own Bob measurement. The following bounds hold for the actual marginal, including all its complex coherences. The displayed endpoints round outwards to six decimal places.

| Entry | Lower | Upper |
|---|---:|---:|
| $G_{00}$ | 0.296212 | 0.396593 |
| $G_{11}$ | 0.292006 | 0.364626 |
| $G_{22}$ | 0.240601 | 0.349114 |
| $\operatorname{Re}G_{01}$ | −0.040194 | 0.037957 |
| $\operatorname{Im}G_{01}$ | −0.039113 | 0.039460 |
| $\operatorname{Re}G_{02}$ | −0.038547 | 0.037429 |
| $\operatorname{Im}G_{02}$ | −0.034022 | 0.039428 |
| $\operatorname{Re}G_{12}$ | −0.037157 | 0.043924 |
| $\operatorname{Im}G_{12}$ | −0.041528 | 0.042168 |

The 1,892 certified half-spaces below also give $\lVert G-I/3\rVert_F<0.118$ and $\lVert G-I/3\rVert_{\mathrm{op}}<0.09632$. In particular every viable marginal has full rank. The coordinate extrema are sharp for the finite outer polytope. Whether its vertices are viable is a separate feasibility question. [Rational coordinate extrema](bounds.json)

## Single-word half-spaces

For a word $w$, any measurement covering $w$ gives a decomposition of $G$ into positive operators, each supported on one of the six perpendicular planes selected by $w$. If $H$ has positive compression on each selected plane, every summand has nonnegative trace against $H$, and $\operatorname{tr}(HG)\ge 0$. The certificate lists 1,892 such $H$ across 106 distinct words. For each plane, the verifier encloses the two diagonal entries of the compression and both parts of its off-diagonal entry, then proves its diagonal entries and determinant positive using integer arithmetic. Every word and rotation used in discovery receives its own six-plane check. [Cut pool](cuts.json) · [Exact plane checks](../../round14/obstructions/verify.py)

A row is stored as a six-outcome word and nine integers giving the diagonal entries of $H$, followed by the real and imaginary parts of $H_{01},H_{02},H_{12}$ in that order. In the eight independent real coordinates $x=(G_{00},G_{11},\operatorname{Re}G_{01},\operatorname{Im}G_{01},\ldots,\operatorname{Im}G_{12})$, substitution of $G_{22}=1-G_{00}-G_{11}$ writes each half-space as $a_i x+b_i\ge0$. The verifier checks a nonnegative rational combination of these rows for each signed coordinate extremum. A matching rational vertex satisfies all 1,892 inequalities at equality in the objective. These checks also cover $G_{22}$. [Verifier](verify.py) · [Dual and vertex discovery](fit_bounds.py)

## Norm certificate

Set $y=x-(1/3,1/3,0,0,0,0,0,0)$ and $Q=\lVert G-I/3\rVert_F^2=2\sum_{k=0}^7y_k^2+2y_0y_1$. For each cut put $p_i=3\operatorname{tr}(H_iG)/10^8$. The product of any two $p_i$ is nonnegative. The certificate gives 44 nonnegative rational multipliers for which the polynomial $Q+\sum_{i,j} m_{ij}p_ip_j$ is almost constant. The verifier expands it over the rationals and adds the absolute values of all its nonconstant coefficients to its constant term. Since $|y_k|\le1$, this gives the rigorous bound

$$
Q\le\frac{69576344196250183418431963}{5000000000000000000000000000} < (0.118)^2.
$$

For each eigenvalue $d$ of the traceless matrix $G-I/3$, the other two eigenvalues sum to $-d$. Their squared sum is at least $d^2/2$, so $|d|^2\le 2Q/3 < (0.09632)^2$. [Product certificate](radius.json) · [Discovery](fit_radius.py)

Run `python3 -B verify.py` in this directory. Replay uses the Python standard library and the archived rational geometry. The numerical discovery tools use NumPy, SciPy and Clarabel. The command `python3 discover.py candidate-cuts.json` runs six passes of the word-cut search and writes a fresh pool to the named file. Each pass optimizes single-word Lorentz cone duals at candidate state extrema. The cut search shifts the Hermitian forms by a scalar and rounds the coefficients to integers before verification. [Word-cut discovery](discover.py)
