# Round 38 — Spectral restrictions for perpendicular type 3

**The exclusion now covers both ends of the ordered spectral domain for every marginal eigenbasis and all four complex companion bases.** The interior remains open.

Let $u,v$ be perpendicular qutrit rays, each repeated in two of Alice's first four projective bases. The fifth measurement can be any finite POVM. Let $\lambda_1\le\lambda_2\le\lambda_3$ be the eigenvalues of Alice's trace-one marginal. If a perfect quantum strategy has no perfect classical strategy, all the following inequalities must hold.

| Quantity | Necessary range |
|---|---|
| Smallest eigenvalue | $3/25<\lambda_1<3/10$ |
| Middle eigenvalue | $7/30<\lambda_2<5/12$ |
| Largest eigenvalue | $2/5<\lambda_3<27/50$ |
| First gap | $\lambda_2-\lambda_1<1/4$ |
| Second gap | $\lambda_3-\lambda_2<3/10$ |

**Equality at any stated bound is excluded.** The proof allows repeated eigenvalues, pure or mixed shared states and any finite family of finite Bob POVMs. In particular it excludes a $5\times8$ game whenever even one bound fails. See the [spectral proof](spectra/PROOF.md) and [exact projection verifier](spectra/verify.py).

![The two Round 28 bounds and the smaller polygon permitted by Round 38, with the earlier interior exclusion marked](region.svg)

## How much of the spectrum is left?

In the $(\lambda_1,\lambda_3)$ plane the ordered trace-one spectra form a triangle with vertices $(0,1/2),(1/3,1/3),(0,1)$. The two [Round 28](../round28/README.md) scalar bounds $\lambda_1>1/20$ and $\lambda_3<59/100$ left 43.42% of this area. The new bounds leave exactly $511/2500$, or **20.44%**. This removes **52.92%** of the area allowed by those two earlier bounds. These are areas in spectral coordinates, without weighting by eigenbases, and do not count any further exclusions inside the polygon.

The vertices of the closure, in cyclic order, are
$$
 (1/6,5/12),\ (1/5,2/5),\ (3/10,2/5),\
 (7/30,8/15),\ (11/50,27/50),\ (3/25,27/50),\ (3/25,51/100).
$$
The [rational calculation](region.py) clips the ordered triangle by each half-plane and applies the shoelace formula. The sides inherited from eigenvalue ordering may contain points with equal eigenvalues. The sides from strict bounds are excluded. The polygon also implies a condition number below $9/2$ and purity $\operatorname{tr}\rho_A^2<527/1250$. The latter follows by convexity, with the maximum on the closure at $(3/25,27/50)$.

The [Round 37 neighbourhood](../round37/README.md) remains excluded inside the polygon. To check a positive proportional triple in any order, run from the project directory

```sh
python3 -B round38/region.py 17 29 54
python3 -B round38/region.py 5 6 10
python3 -B round38/region.py 12 13 21
```

The first hits the new upper bound, the second lies in the earlier neighbourhood, and the third gives no conclusion. The tool uses exact rational comparisons and only tests these two results. Use `--check` for the area and boundary checks or `--svg` to regenerate the illustration.

## Marginal restrictions valid at every spectrum

Let $w$ be the common perpendicular. Divide the marginal by its $ww$ entry and write
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&1\end{pmatrix}
$$
after rephasing $u,v$. The singular case is [already excluded](../round16/planes/PROOF.md). Three ingredients give the uniform result.

1. **A family of joint forms.** For two complex couplings, zero trace against $G$ defines an ellipsoid. Each point on it allows an outcome selection in every old basis. Maximizing over the ellipsoid at each fifth outcome, then using POVM completeness, gives $x+y>16/17$. A weighted version controls both couplings in terms of $x,y,|c|$. [Proof](single/PROOF.md) · [Polynomial checks and rational input test](single/verify.py)
2. **One companion plane at a time.** The equatorial inequality bounds each projected fifth outcome for every possible pair of old axes. A matrix positivity check accounts for the whole unknown column coupling this plane to the other repeated ray. This leaves a cover in two variables. In both orientations the 217 cells prove
$$
 x<3/4,\qquad x^2+5h^2+(2/5)|c|^2<(21/25)y.
$$
   The coefficient 5 improves to 9 when $x\ge11/25$ and $h\ge x/5$. [Proof](plane/PROOF.md) · [Exact checker](plane/verify.py)
3. **A three-variable projection.** The trace, half-difference of the repeated populations and magnitude $|c|$ suffice. The argument bounds $h^2+g^2$ and uses a Schur complement where a norm estimate loses too much. It closes 22,329 boxes over the whole marginal domain, proving the spectral restrictions above. [Derivation](spectra/PROOF.md)

A separate [two-plane argument](moment/PROOF.md) with [70 cells](moment/verify.py) excludes
$$
 \max(h,g)\le1/500
$$
at **every spectrum**, including arbitrary coherence $c$ between the repeated rays. In trace-one units this requires $\max(|(\rho_A)_{uw}|,|(\rho_A)_{vw}|)>1/1250$ for any survivor. Also, every unit ray in the support of any nonzero fifth effect must have projector distance greater than $1/500$ from $w$. This makes the qualitative [Round 27 gap](../round27/block/PROOF.md) quantitative.

A [shorter argument](strong/PROOF.md) gives $\lambda_3<5/9$ using the unweighted joint inequality and a two-dimensional rational cover. This proof is independent of the projected sphere cover. The [purity criterion](strong/PURITY.md) gives an alternative formulation of single-word feasibility in dimension three.

## What remains open

The inequalities leave a genuine interior to investigate. For example, take $x=y=13/20$, $c=0$ and $h=g=1/10$. The spectrum after trace normalization is $(12,13,21)/46$. This example passes the population inequalities and the coupling gap. It even passes the full weighted ellipsoid family. In the [notation of that proof](single/PROOF.md), $s=13/10$, $a=s/(1-|\rho|^2)\ge s$. The block $aT-A$ has positive diagonal, determinant $(13/20)^2$ and trace $2a-s$, so
$$
 b^*(aT-A)^{-1}b\le\frac{(2a-s)/50}{(13/20)^2}<a-1.
$$
Thus $G\prec a\operatorname{diag}(T,1)$ for every allowed $T$. This is a test case for stronger joint constraints. Passing these bounds does not supply a fifth measurement, a Bob measurement or a winning strategy. The complete perpendicular type 3 exclusion and unrestricted $5\times8$ remain open.

## Replay

Run the [combined verifier](verify_all.sh) from the project directory.

```sh
JOBS=12 bash round38/verify_all.sh
```

The final combined replay passed in 55 seconds with 12 workers. It checks [13 digests](SHA256SUMS), including the unchanged [joint trace routine](../round37/traces.py), then replays the identities, covers and area checks. Use Python 3.9 or newer and a C++17 compiler supporting signed 128-bit integers. The interpreter and compiler can be set with `PYTHON` and `CXX`. The sphere searches may propose witnesses in floating point. Every acceptance uses directed rational bounds or exact integer arithmetic. Counts and timing can vary with the compiler. The plot is illustrative and is outside the verification path. The earlier interior certificate has its [own replay](../round37/verify_all.sh).
