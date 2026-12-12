# Round 33 — The symmetric marginal and the full symmetric family

**The $C=19/20$ case is closed for all companion bases.** In fact the entire symmetric family below is excluded. The result holds for mixed or pure shared states with the specified Alice marginal, arbitrary finite fifth Alice POVMs, and any finite number of finite Bob POVMs. In particular a $5\times8$ game in this profile cannot have a perfect quantum strategy without a perfect classical strategy.

In the perpendicular type 3 profile two Alice bases contain $u$, two contain $v\perp u$, and $w$ is the common perpendicular. Choose phases in this frame and define
$$
 a_C=\left(\sqrt{(1-C)/2},\sqrt{(1-C)/2},\sqrt C\right),\qquad
 b=(1,-1,0)/\sqrt2,\qquad
 \rho_C=\frac{5I+5a_Ca_C^*+bb^*}{21}.
$$
The largest and middle eigenrays are $a_C$ and $b$. At $C=19/20$, $a_C=(1,1,\sqrt{38})/\sqrt{40}$. Neither repeated ray is a marginal eigenvector. The scaled marginal at this point is
$$
 21\rho_{19/20}=\frac18\begin{pmatrix}
 45&-3&\sqrt{38}\\
 -3&45&\sqrt{38}\\
 \sqrt{38}&\sqrt{38}&78
 \end{pmatrix}.
$$

## Results

| Exclusion | Exact proof |
|---|---|
| $189/200\le C\le191/200$, including the requested point | [Both companion planes at the same fifth outcome](paired/PROOF.md) |
| Every trace-one marginal with $\|\rho-\rho_{19/20}\|_{\rm op}\le1/840$, allowing changes to eigenvalues and eigenvectors | [Two covers and an operator-norm bound](schur/PROOF.md) |
| $9/10\le C\le1$ | [Eleven closed intervals](schur/ARC.md) |
| $0\le C\le9/10$ | Round 32's [lower band](../round32/structure/PROOF.md) and [projected fifth argument](../round32/qubit/PROOF.md) apply because $b_w=0$. |

### Why both planes matter

There is an [explicit fifth basis](single/PROOF.md) passing the positive word decompositions for all twelve words formed by taking $u$ twice, one companion from each of the two bases through $v$, and a fifth outcome. The opposite plane rules out one of these very same fifth rays. The word using both repeated rays rules out each of the other two. This demonstrates the limitation of restricting attention to the first twelve words.

The [pointwise proof](paired/PROOF.md) keeps $f$ fixed while using the $(v,w)$ plane to bound $|(Gf)_v|^2$, where $G=21\rho_C$. A joint form on both planes turns this into seven bounds of the form
$$
 300|f_v|^2\ge \tau |(Gf)_w|^2-k|(Gf)_u|^2 .
$$
One such bound takes $(\tau,k)=(2,50)$. When $(Gf)_u=0$, it still gives positive information if $(Gf)_w\ne0$. Combining these bounds with the $(u,w)$ tests contradicts fifth-measurement completeness. The reference replay checked 15,678 axis-patch pairs in the first cover and 96,990 in the second.

The [operator-ball proof](schur/PROOF.md) gives an independent route. It includes local forms with a zero repeated-ray diagonal and uses a second list to handle geometries where only one plane needs such a form. The [arc proof](schur/ARC.md) checks 295,908 patch pairs. Both use integer and rational certificates.

## Replay

From the project directory run

```sh
bash round33/verify_all.sh
```

The [combined replay](verify_all.sh) checks the manifest, all four Round 33 verifiers and the two Round 32 covers used for the lower part of the family. It uses standard-library Python 3 and a C++17 compiler supporting signed 128-bit integers. Set `PYTHON` or `CXX` to choose the executables. All acceptance decisions are exact. The floating-point proposals for directions and affine functions must pass integer or rational tests.

For the requested point alone, `python3 -B round33/schur/verify.py` verifies the larger operator ball using only Python. To reproduce the joint pointwise argument, run `python3 -B round33/paired/verify.py`. The [arc verifier](schur/arc.py) and [one-plane example](single/verify.py) are also independently runnable.

## Remaining scope

The full symmetric result uses equal top-eigenray weights on the repeated rays and the stated antisymmetric middle eigenray. It leaves other marginal eigenbases, the general perpendicular type 3 profile and unrestricted $5\times8$ open. A next test is to keep the two top weights equal while varying the middle ray in $a_C^\perp$. This introduces the phase and amplitude absent from the symmetric family.
