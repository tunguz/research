# A linear contradiction for three ten-cycles

All five $3C_{10}$ representatives in the [cycle enumeration](../repeated/cycles_verify.py)
exclude a perfect quantum strategy, even with additional zeros and in
arbitrary finite dimension. The same elementary test also excludes the
lexicographically first $3C_{10}+C_6$ representative with all cycle
edges present. The latter is one probe of the six-input case.

Purify the state and dilate the local POVMs to projectors on larger local
spaces. For a common dilation one can initialize a fixed ancilla and
extend each measurement isometry separately to a unitary. Write $P_i$
for one party's outcomes and $Q_c$ for the other's. The two families
commute across parties. For outcomes $i,j$ of different inputs on the
same side put
$$
 d_{ij}=\|(P_i-P_j)\psi\|^2,
 \qquad d^c_{ij}=\|(P_i-P_j)Q_c\psi\|^2.
$$

Only three elementary facts are needed in addition to normalization
and nonnegative joint probabilities.

* The two squared norms of $(P_i-P_j)Q_c\psi$ and
  $(P_i+P_j-I)Q_c\psi$ add to $p_c$. Hence $0\le d^c_{ij}\le p_c$.
  When $p_{ic}=0$, the first distance is exactly $p_{jc}$.
* For every opposite input $Y$, orthogonality gives
  $\sum_{c\in Y}d^c_{ij}=d_{ij}$.
* For any same-party triple $X$ different from the input of $i$,
  $\sum_{j\in X}(P_i-P_j)^2=I+P_i$. Therefore
  $\sum_{j\in X} d_{ij}=1+p_i$ and
  $\sum_{j\in X} d^c_{ij}=p_c+p_{ic}$.

Use these equations in both orientations. [distances.py](distances.py)
builds a list of identities followed by nonnegative linear expressions.
The [integer certificates](distances.json) give pairs of row indices
and multipliers. The checker permits negative multipliers only for
identities. All coefficients except the constant cancel, leaving a
strictly negative integer as a sum of nonnegative quantities.

From Round 46 run `python3 -B certificate/distances.py`.
Only the template names are read from the cycle archive. The proof
uses no numerical solver or semidefinite multipliers. Optional discovery
with `python3 -B certificate/build.py` uses SciPy and NumPy to propose
multipliers and checks the integers before writing.
