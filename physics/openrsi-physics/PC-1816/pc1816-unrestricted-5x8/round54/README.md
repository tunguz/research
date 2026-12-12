# Round 54 · Eight real measurements

**Any eight real qutrit POVMs admit a selection of one refined answer per measurement with all pairwise absolute inner products greater than $1/288$.** This includes pairs on the same party. The proof allows arbitrary finite answer counts and effect ranks. The vectors are unit directions, so the gap is for amplitude before multiplying by the weights of the effects.

The [spherical theorem](caps/PROOF.md) is sharp for a single list. At threshold $17/24$ the probability that a random real direction misses all the caps of a tight frame is at most $1/8$, attained by an orthonormal basis. An elliptic maximum argument reduces frames of six independent projectors to the boundary. For shorter lists the proof uses [lens inequalities](caps/LENS.md) and 20,849 exact linear contradictions. The covering argument gives strict simultaneous selection even at the sharp threshold.

## What this excludes

Write the pure state amplitude for normalized refined effects as $p^*Dq$, absorbing a conjugation into one side. A nonzero amplitude means positive probability. If both parties have real measurements in these coordinates and there exists a scalar $c$ with
$$
 \|cD-I\|_{\rm op}\le1/288,
$$
then any split of the eight inputs, in particular **4×4**, has a deterministic response. Refine the real effects by real spectral decompositions and apply the selection above. The amplitude changes by at most the displayed error. Coarse-graining the selected answers preserves positivity.

For a real pure state and real measurements one can perform the real singular value decomposition. Writing $s_1\ge s_2\ge s_3$ for Schmidt amplitudes, the sufficient condition becomes
$$
 \frac{s_1-s_3}{s_1+s_3}\le1/288,\qquad\text{equivalently}\qquad
 287s_1\le289s_3 .
$$
Use $c=2/(s_1+s_3)$ in the diagonal basis. For a general complex state this ratio alone does not justify making the measurements real in the Schmidt coordinates.

There is also a perturbation version. Suppose the lists of actual refined unit vectors can be matched to real reference frames, within Euclidean distances $\delta_A,\delta_B$ respectively after phases. Only the reference lists need satisfy the real hypotheses. If
$$
 \|cD-I\|_{\rm op}+\delta_A+\delta_B\le 1/288 ,
$$
the same conclusion follows by the triangle inequality, using unit norm of the actual vectors. Any mixed state with a positive-weight pure component covered by the argument inherits its deterministic response. No uniform probability bound is asserted for arbitrarily small effect weights.

## Filtering an answer

An independent [three-input extension and four-input counterexample](condition/PROOF.md) tests one possible use of the Round 53 result. At maximal entanglement any prescribed Bob answer extends to a response if Alice has three inputs. With four inputs even a family of ternary Bob measurements can prevent every response that uses one specified answer. The example still has an unrestricted classical response.

## Limits and replay

The unrestricted minimum remains **16 to 45**. The real-frame bound does not treat arbitrary complex frames or general real states. A numerical test seeking the stronger all-state result produced a spurious separation after scaling nearly null rows. The exact claims here use none of its output.

From this directory run the following with Python 3.9+ and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
sh verify_all.sh
~~~

No numerical solver, compiler or third-party package is required for replay. The supplied C++ code is for [optional regeneration](caps/LENS.md#optional-regeneration). The proofs above give the analytic reductions. The scripts check the finite inequalities, tree and controls.
