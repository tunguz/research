# PC-1816 · Non-maximally entangled states: the steering-picture search

**Question.** Can a two-qutrit state that is *not* maximally entangled support a 5×8 (or 4×11) pseudo-telepathy game? The earlier search (`../search`) was exhaustive over Alice configurations that do well with the maximally entangled state, and it tested only 36 of them at other states. Configurations designed *for* a non-maximal state were never searched. This folder searches them.

**Answer: no game found, and the question stays open.** What this folder adds:
- an exact description of what changes away from the maximally entangled state (§1–§2);
- exact obstruction rules (§3);
- computational evidence that the new freedom is much weaker than the combinatorics suggests (§4).

Every configuration that combinatorics allows and that was tested turned out to be unrealizable with a Schmidt-rank-3 state, or realizable but with Alice words that no Bob POVM can exclude.

**Update ([`../attack`](../attack/README.md)).** Later work on this folder's results found the following:
- The 4×11 result below is now **exact within this model**. The UNSAT proof is DRAT-checked, and every blocked graph has an exact certificate.
- 25 of the 28 four-setting cores and 55 of the 137 five-setting cores are certified unrealizable.
- The realizer's state box (§4.2) did not cover the whole admissible region. Re-tested over all of it, every archived core still holds (numerically).
- The 5×8 loop still has not converged.
- Most exact cores learned for 5×8 rely on the distinct-ray assumption, and many are realizable once rays from different settings coincide.

**Update ([`../round2`](../round2/README.md) §6).** Round two wrote the metric-power closure into the SAT formula itself.
- **No game with 3 or 4 Alice settings exists in this model for any number of Bob settings** (exact, DRAT-checked twice, core-free).
  - This removes the bound B ≤ 11 below.
  - It also holds in a variant of the model in which rays from different settings may coincide (M1's coincident-ray model).
- A second coincident-ray model (M2) rules out 4×B for B ≤ 11 and 3×B for every B (exact, DRAT-checked).
- For 5 settings the closure is satisfiable already at 5×3, so metric-power reasoning alone cannot settle 5×8. It remains open. One 5×8 witness falls to a zero-pattern expansion step, so it is not established that only algebraic certificates can close it.

---

## 1. The steering picture for a general state

Take the state Σ λ_i |ii⟩ and G = diag(λ_i²). Alice's outcome (x, a), with measurement vector φ_{x,a}, steers Bob to

  s_{x,a} = Λ conj(φ_{x,a}),  with Σ_a s_{x,a} s_{x,a}^* = G.

Bob's rank-one effects β satisfy Σ ββ^* = I. An outcome pair has probability zero iff β ⊥ s.

- **Within one Alice setting**, the steered vectors are K-orthonormal (K = G⁻¹). They are mutually orthogonal only for G = I, or for a setting whose vectors are eigenvectors of G.
- **Across settings**, two steered vectors are orthogonal iff φ_u^* G φ_v = 0. Call such a pair **G-adjacent**. For G = I this is ordinary orthogonality.

The maximally entangled state gets 15 orthogonalities for free: each steered vector is orthogonal to its two partners in the same setting. This is what makes shared rays so effective there. A general state loses these and gains freedom in the cross-setting pattern. For example, a Bob basis can now be orthogonal to one vector of an Alice setting per Bob vector, which a 3×3 unitary forbids. Counting local incidence patterns alone, a single Bob basis could then exclude up to 153 of the 243 words, versus 25 at G = I without shared rays. Those patterns are not simultaneously realizable in general.

The degree-of-freedom count is 30 for five Alice bases plus G, modulo symmetry. Each G-adjacency costs 2 real conditions, so a generic configuration carries about 15 of them. At G = I there are 22 degrees of freedom (about 11 cross-setting orthogonalities) *plus* the 15 free ones.

## 2. Bob bases built from steered states

If steered vectors of different settings are mutually orthogonal, Bob can measure in a basis made of them ([`graph_sat.py`](graph_sat.py)):

| Bob basis | Excludes an Alice word w iff |
|---|---|
| T1(u) = {ŝ_u, two vectors spanning u⊥} | w contains u and a G-neighbour of u |
| T2(u,v) = {ŝ_u, ŝ_v, perp}, u ~ v | T1(u) ∪ T1(v) |
| T3(u,v,w), a triangle | each of u, v, w has a G-neighbour in w |

T1 is exactly "Bob shares Alice's ray" from the maximally entangled case, transported to general G. Bob's first vector is the normalized steered state Λ·conj(φ_u) itself. In the convention of `../search`, where Bob's vectors resolve G, it reads G·conj(φ_u).

## 3. Exact obstruction rules (any Schmidt-rank-3 state; Alice's 15 steered rays distinct)

1. **C4-free.** Two distinct rays of C³ have exactly one common perpendicular.
2. **At most two G-neighbours in any one setting**, because three would span C³.
3. **No hexagon between two settings.** A 3×3 matrix U'^*GU with only permutation entries nonzero forces U to be an eigenbasis of G and U' = U.
4. **Pole rule.** If v ⊥ X_i, X_j (two steered vectors of setting X), then v ∝ K·X_k, because X is K-orthonormal.
5. **Positivity.** x^*K^n x > 0 for every integer n.

These rules combine into proofs. Example (a learned core): v ⊥ C₀, C₁ gives v ∝ K C₂; C₂ ⊥ E₀, E₂ gives C₂ ∝ K E₁; so v ∝ K² E₁. Then v ⊥ E₁ would mean E₁^*K²E₁ = 0, which is impossible. [`deduce.py`](deduce.py) closes a graph under rules 4–5 with exponent bookkeeping. Any contradiction it reports is a rigorous unrealizability proof.

Most learned cores need more than rules 4–5, but the cores checked by hand are still positivity obstructions. Example: the first core, 8 edges on settings A, B, C:
- edges A₁B₁, A₁C₁, A₂C₀, A₂C₁, B₀C₀, B₀C₂, B₁C₁, B₁C₂;
- the pole rule gives A₂ ∝ KC₂, B₀ ∝ KC₁ and B₁ ∝ KC₀;
- B₀ ⊥_K B₁ then gives C₁^*K³C₀ = 0;
- A₁ ⊥ KC₀, A₁ ⊥ C₁ and A₁ ⊥_K A₂ need a 2×2 determinant to vanish.

In the orthonormal basis c_j = K^{1/2}C_j, let B ≻ 0 be the matrix of K. The two conditions read (B²)₁₀ = 0 and (B⁻¹)₁₁B₂₂ = (B⁻¹)₂₁B₁₂. Eliminating B₁₂B₂₀ with the first turns the second into

  B₂₂(B₀₀B₂₂ − |B₀₂|²) + B₀₀|B₁₂|² + |B₀₁|²(B₀₀ + B₁₁) = 0.

That is impossible: the first term is a positive principal minor times B₂₂, and the others are nonnegative. Numerically this core was realizable only as G degenerates, exactly as this inequality predicts.

## 4. Computations

**4.1 Combinatorics alone is far too permissive.** Under rules 1–3 with steered-basis Bob settings, SAT finds covers of all 243 words with 12 G-adjacencies and only **3** Bob settings, all inside three Alice settings. So geometry, i.e. realizability, decides everything.

**4.2 Realizability.** [`real3.py`](real3.py) solves φ_u^*Gφ_v = 0 on the required pairs by Levenberg–Marquardt with an analytic Jacobian. G = diag(1, e^{s₁}, e^{s₂}) with |s| ≤ 5, so Schmidt ratios stay below about 12. Every SAT candidate tested is unrealizable. Each minimal unrealizable core (deletion filter, re-confirmed with 96 starts) shows the same signature ([`probe_cores.py`](probe_cores.py)): the best residual falls steadily as the allowed conditioning grows (e.g. 6·10⁻⁴ → 2·10⁻⁷ → 10⁻¹⁰ → 10⁻¹⁵), with the optimum pinned at the bound. These graphs are realizable only in the limit of a degenerate state.

**4.3 Counterexample-guided loops** ([`cegar.py`](cegar.py)): SAT proposal, realizability test, core extraction, then blocking of the core under every relabelling of settings and outcomes.
- **4×11 (product 44, which would also beat 45): UNSAT after 28 cores.** Once lex-leader symmetry breaking was added ([`symbreak.py`](symbreak.py)), the solver proved it in 4 s; without it, the same proof had not finished after 15 minutes. No G-adjacency graph on four settings that obeys rules 1–3 and avoids the 28 cores lets ≤ 11 steered-basis Bob settings exclude all 81 words.
- 5×8: blocking every relabelling does not scale here, because a five-setting core expands to 466,560–933,120 clauses. With symmetry breaking, large cores are blocked lazily instead: only the relabelled copies actually met, found by subgraph embedding ([`embed.py`](embed.py)). That is sound, because the lex-least relabelling of a realizable configuration is realizable and contains no core. **Not converged:** after 45 minutes it had learned 137 cores (7 on three settings, 45 on four, 85 on five; 12 of them exact under rules 4–5) and found no realizable cover. It was paused and resumes from `results/cegar_B8_state.json`.

Of the 4×11 cores, 2 are exact contradictions under rules 4–5 (one of them also uses distinct rays). The rest are numerical: realizable only as the state degenerates. Long probes of 7 of these cores ([`probe_cores.py`](probe_cores.py), `results/probe_P4B11.log`; 48 starts × 20,000 iterations at each bound) show the same steady decrease with G pinned at the bound. Several cores give *identical* residual sequences (6.4·10⁻⁴, 2.3·10⁻⁷, 7.6·10⁻¹¹), which suggests they share a common sub-obstruction. Two cores (10 and 8 edges) reach 10⁻¹⁶–10⁻¹⁷ at the loosest bound with G just short of it (eigenvalue ratio about e⁹), so the evidence for those two is weaker.

In 7 of 8 sampled cores, the near-solutions degenerate toward a state with one dominant Schmidt probability (g₁/g₂ = 29–388) and a vanishing smallest one ([`degen_dir.py`](degen_dir.py)). The lemma in §4.4 already rules out every game in the dominant-coefficient regime. The eighth core degenerates with g₁ = g₂ and g₃ → 0, which the lemma does not cover.

**Scope of these UNSAT results.** The model counts exclusions only through *cross-setting* G-adjacency. Three mechanisms are not counted:
- orthogonality between steered vectors of the same setting, which is automatic at G = I (Cabello's mechanism) and possible for settings aligned with G's eigenvectors;
- Bob vectors on special lines (perpendiculars of two steered vectors);
- coincidental extra incidences.

So they rule out the new mechanism on its own, not every game. They also assume Alice's measurement vectors are pairwise distinct across settings. The numerical cores were not certified here. The 4×11 verdict has since been made exact without them ([`../attack`](../attack/README.md) §2.2).

**Every word containing a G-adjacent pair** ([`nit_sat.py`](nit_sat.py), exact SAT under rules 1–3):
- impossible with 3 settings;
- needs ≥ 15 G-adjacencies with 4 settings, against about 12 that the degrees of freedom allow generically;
- needs ≥ 15 with 5 settings, which is exactly the generic budget, and 15 suffice combinatorially.

**4.4 Greedy realizable configurations** ([`greedy_rich.py`](greedy_rich.py), [`cg_general.py`](cg_general.py)). 48 trajectories grow G-adjacencies one at a time, greedily by coverage, keeping an exact realization. Degenerate solutions are rejected: without that filter the optimizer collapses all five Alice bases onto one basis. Maximal non-degenerate configurations carry 12–15 G-adjacencies (24 of the 48 have 14). Steered-basis Bob settings then cover 221–231 of the 243 words with 8 settings.

Scored over *all* Bob POVMs at their own state, **all 48 configurations are dead**: each has 8–14 Alice words that no Bob POVM can exclude, so no number of Bob settings works. This includes the 32 configurations whose G has eigenvalue ratio below 4, which the lemma below does not cover.

**A lemma on unbalanced states (exact, any Alice POVMs, any number of Bob settings).** Suppose a word's normalized steered vectors all have overlap² > 2/3 with one unit vector v. Then H = I − c·vv* with c slightly above 3 has Tr H < 0 and is positive on every plane α⊥. So the identity is not a sum of positive operators supported on those planes, and no Bob POVM (Σββ* = I) has all its vectors in them: the word cannot be excluded. Now take a pure state whose largest Schmidt probability g₁ exceeds 4·max(g₂, g₃). Refine Alice's effects to rank one, which preserves pseudo-telepathy. Every Alice setting then has an outcome with |φ₁|² ≥ |φ|²/3, by averaging Σ_a|φ_{a,1}|² = 1 against Σ_a|φ_a|² = 3. The steered vector of that outcome has overlap² ≥ g₁/(g₁ + 2 max(g₂, g₃)) > 2/3 with the dominant eigenvector. So **no pseudo-telepathy game of any size exists for such states.**

## 5. What remains open

Bob vectors that are not steered states, such as lines orthogonal to two steered vectors (Cabello's Bob bases are of this kind), are outside the steered-basis model. The any-POVM scoring includes them only for configurations already built. A complete search would need two things: the general model (Bob line vectors as unknowns; [`real3.py`](real3.py) already supports them), and a better way to block symmetric cores than listing every relabelling. For 4×11 within the steered-basis model, exact certificates now replace the numerical cores ([`../attack`](../attack/README.md)). For 5×8 they do not yet.

## Files

| File | Role |
|---|---|
| `graph_sat.py` | SAT model: G-adjacency graph, steered-basis Bob settings, rules 1–3 |
| `real3.py` | realizability (analytic Jacobian; also supports Bob line vectors) |
| `realize.py`, `real2.py` | earlier realizers (slower; `realize.check_game` verifies a game from probabilities) |
| `cegar.py` | SAT + realizability loop |
| `core.py`, `probe_cores.py` | core extraction; conditioning probes |
| `deduce.py` | exact pole/positivity reasoning |
| `symbreak.py`, `embed.py` | lex-leader symmetry breaking; core embedding for lazy blocking |
| `degen_dir.py` | direction in which a core's near-solutions degenerate |
| `nit_sat.py` | "every word contains a G-adjacent pair" (exact SAT) |
| `greedy_rich.py`, `cg_general.py`, `bridge.py`, `eval_configs.py` | realizable configurations and their any-POVM scoring |
| `sym_z5.py` | Z₅-symmetric ansatz (written, not run to completion) |
| `results/` | logs and learned cores |

## Replay

Requires NumPy, SciPy, python-sat, and CVXPY with Clarabel (for the any-POVM scoring, via `../search`). From this folder:

```
python3 test_real2.py                                   # realizer sanity checks (core: no; matching/path/triangle: yes)
python3 deduce.py results/cegar_B8_state.json           # exact contradictions among learned cores
python3 nit_sat.py 3                                    # 3 settings: no graph makes every word contain an adjacent pair
python3 cegar.py --P 4 --B 11 --lex --state results/cegar_P4B11_state.json    # reloads 28 cores -> UNSAT
python3 cegar.py --P 5 --B 8 --lex --lazy-above 40000 --extra-cores results/cegar_P4B11_state.json \
                 --state results/cegar_B8_state.json    # resumes the 5x8 loop from its saved cores
python3 greedy_rich.py 48 24 && python3 cg_general.py results/greedy_rich.json 12   # realizable configurations, any-POVM scoring
```
