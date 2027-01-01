# A uniform magnetization deficit on critical cubic Ising tori

Bojan Tunguz · TabulAI · bojan@tabul.ai · 1 January 2027

## What is proved

The model is the critical nearest-neighbor ferromagnet on the simple cubic lattice with a uniform reduced field. The response is the signed mean per spin. The free-box bulk pressure agrees with the periodic limit. One finite-size constant works for every positive field, then for every locally uniform subsequential limit of the normalized partition functions. No uniqueness of the torus limit is assumed.

* [UniformDeficit.lean](research/jacobi_bounds/clmx/UniformDeficit.lean) contains `Ising3D.uniform_magnetization_deficit`, Theorem 1.1 and Corollary 1.2. See the [expanded statement](research/jacobi_bounds/clmx/DefStatement.lean).
* [ScaleLimit.lean](research/jacobi_bounds/clmx/ScaleLimit.lean) contains `Ising3D.scaling_limit_deficit`, Corollary 1.3 with the finite-volume estimates for the same constants. The [separate proposition](research/jacobi_bounds/clmx/ScaleStatement.lean) expands the observables in terms of Gibbs weights.
* [ScaleNormal](research/jacobi_bounds/clmx/ScaleNormal.lean) proves compactness. [ScaleSlopes](research/jacobi_bounds/clmx/ScaleSlopes.lean) uses supporting secants. [ScaleLog](research/jacobi_bounds/clmx/ScaleLog.lean) treats the real logarithmic derivative. [ScaleEstimate](research/jacobi_bounds/clmx/ScaleEstimate.lean) passes the inequalities to the limit. [ScaleTail](research/jacobi_bounds/clmx/ScaleTail.lean) and [ScaleIntegral](research/jacobi_bounds/clmx/ScaleIntegral.lean) give the two-sided bound on the integral over all positive fields.
* The formal result gives existence of the constants and of a calibration. The additional comparison giving 9 under the susceptibility ratio assumption in Section 6.1 is outside the formal result.

## Reproduce the checks

Use Git, Python 3.11 or newer and the pinned Lean 4.37.0-rc1 toolchain with `lean`, `lake`, `leanexport` and `nanoda_bin` on PATH. Work from the directory containing this README. Check the file manifest before building.

```sh
shasum -a 256 -c SHA256SUMS
src=research/jacobi_bounds/clmx
sh "$src/verify.sh" fetch sources build
sh "$src/scale_verify.sh" build trace control
sh "$src/scale_verify.sh" export rust
```

The setup downloads the pinned CLMX repositories and Lake dependencies. The supplement ships the local sources. It omits precompiled libraries. The upstream build is substantial. Set LEAN_NUM_THREADS for Lake and SCALE_JOBS for the local build to suit the machine. Build products go under .tools/clmx. The export alone takes about 2.86 GB. Independent replay runs nanoda_bin with eight threads.

The scaling audit compiles the finite theorem as a dependency. To repeat the separate finite-statement comparison, trace, negative controls and independent replay, also run

```sh
sh "$src/deficit_verify.sh" build trace control export rust
```

## Verification records

The [scaling log](research/jacobi_bounds/clmx/scale_evidence.txt) and [finite log](research/jacobi_bounds/clmx/deficit_evidence.txt) include source digests. The scaling run used already built upstream libraries and a fresh local build. Its dependency trace excludes the upstream challenge template. The replay permits only propext, Classical.choice and Quot.sound. The tests mutate propositions in separate temporary directories.

The CLMX [proof](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/7d14b66c2bc91ebcd5ba5d7d6dc376e5452d0fc2) and [model](https://github.com/TheoryLandscape/three-dimensional-ising-model/tree/617ae04d382f30973fb78be89505f12143cf7a9d) revisions are fixed in fetch.py. The setup utilities come from a larger project. Only the stages documented here are needed for this supplement.
