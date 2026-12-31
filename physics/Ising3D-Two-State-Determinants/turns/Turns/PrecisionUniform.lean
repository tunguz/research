import Turns.CycleTraceWord
import Turns.Decay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Simultaneous bounds for both projections of rooted traces

Pointing a transition before projecting the trace eliminates the length
denominator. Rooting the first axis eliminates the factor three. We therefore
work directly with integral Laurent polynomials, multiplying each by its
actual trace product. This avoids clearing denominators by a place-dependent
scalar. The word and all three slow degrees may vary without imposing a
bound on the order of the poles.
-/

noncomputable section
namespace Turns.Precision

open Leading Filter Topology CyclicAlgebra
open scoped LaurentPolynomial

variable {F : Type*} [NormedField F] {x : Parameters F}

/-- One bound for all block entries, including the signed changes of label. -/
theorem block_small (hx : x.Small) (i j : Axis ⊕ Axis) : ‖x.block i j‖ < 1 := by
  have ha := hx.alpha
  have hg := hx.gamma
  have hu := hx.u₃
  have hv := hx.u₄
  have hξ := hx.xi
  have hη := hx.eta
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
      simp [Parameters.block, M, D, H, K, ha, hg, hu, hv, hξ, hη]

/-- The common constant is allowed to depend on the normalized transfer,
including its field of definition. It is independent of all word indices. -/
theorem geometric (hx : x.Small) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ w : TraceIndex, ‖w.traceProduct x‖ ≤ q ^ (w.degree + w.len) := by
  let A := Axis ⊕ Axis
  let r (ij : A × A) := ‖x.block ij.1 ij.2‖
  let b := Finset.univ.sup' Finset.univ_nonempty r
  have hb : b < 1 := (Finset.sup'_lt_iff _).mpr fun ij _ => block_small hx ij.1 ij.2
  let q := max ‖x.δ‖ b
  have hδ : ‖x.δ‖ ≤ q := le_max_left _ _
  have h : ∀ i j, ‖x.block i j‖ ≤ q := fun i j =>
    (Finset.le_sup' r (Finset.mem_univ (i,j))).trans (le_max_right _ _)
  refine ⟨q, (norm_nonneg _).trans hδ, max_lt hx.delta hb, fun w => ?_⟩
  rw [TraceIndex.traceProduct, norm_mul, norm_prod, norm_pow, pow_add]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hδ _) _ (by positivity)
    (pow_nonneg ((norm_nonneg _).trans hδ) _)
  calc
    _ ≤ ∏ _i : Fin w.len, q :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
    _ = _ := by simp

/-- Only finitely many actual rooted words and allocations of the three
slow degrees occur at bounded total degree. -/
theorem degree_proper :
    Tendsto (fun i : TraceWord.Index =>
      (TraceWord.index i).degree + (TraceWord.index i).len) cofinite atTop := by
  refine tendsto_atTop.mpr fun N => eventually_cofinite.mpr ?_
  have hd : {d : Fin 3 → ℕ | ∀ j, d j ∈ Set.Iio N}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Iio N)
  have hf := (Set.finite_Iio N).sigma (fun n _ =>
    (Set.finite_univ (α := TraceWord.Rooted n)).prod hd)
  apply hf.subset
  rintro ⟨n,w,d⟩ h
  change ¬ N ≤ (∑ j, d j) + (n+1) at h
  refine ⟨show n < N by omega, Set.mem_univ _, fun j => ?_⟩
  have hj := Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  change d j < N
  omega

variable {ι : Type*} {w : ι → TraceIndex}

theorem uniform (hx : x.Small)
    (hw : Tendsto (fun i => (w i).degree + (w i).len) cofinite atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in cofinite, ∀ a : F, ‖a‖ ≤ 1 → ‖a * (w i).traceProduct x‖ < ε := by
  obtain ⟨q,h0,hq,h⟩ := geometric hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).comp hw
  filter_upwards [ht.eventually_lt_const hε] with i hi a ha
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt ((h _).trans_lt hi)

/-- Use a ring homomorphism for the substitution ℤ → F so expansion
commutes exactly with the scalar extension. -/
def liftWord (g : ℤ[T;T⁻¹]) (b : F) : F[T;T⁻¹] :=
  LaurentPolynomial.C b * AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom F) g

theorem coeff_liftWord (g : ℤ[T;T⁻¹]) (b : F) (k : ℤ) :
    (liftWord g b).coeff k = (g.coeff k : F) * b := by
  rw [liftWord, show LaurentPolynomial.C b = AddMonoidAlgebra.single (0 : ℤ) b from rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add,
    AddMonoidAlgebra.coeff_mapRingHom, mul_comm]
  rfl

theorem coeff_expand_liftWord (g : ℤ[T;T⁻¹]) (b : F) (n : ℕ) :
    PowerSeries.coeff n (Decay.expand (liftWord g b)) =
      ((PowerSeries.coeff n (Decay.expand g) : ℤ) : F) * b := by
  rw [liftWord, map_mul, Decay.expand_map,
    show Decay.expand (LaurentPolynomial.C b) = PowerSeries.C b from
      LaurentPolynomial.eval₂_C _ _ _, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    mul_comm]
  rfl

variable [IsUltrametricDist F]

/-- A single finite exceptional set works at *every* index of *both*
projections. No bound on pole orders is needed. -/
theorem uniform_both (hx : x.Small)
    (hw : Tendsto (fun i => (w i).degree + (w i).len) cofinite atTop)
    (g : ι → ℤ[T;T⁻¹]) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in cofinite,
      (∀ k, ‖(liftWord (g i) ((w i).traceProduct x)).coeff k‖ < ε) ∧
      (∀ n, ‖PowerSeries.coeff n (Decay.expand
         (liftWord (g i) ((w i).traceProduct x)))‖ < ε) := by
  filter_upwards [uniform hx hw ε hε] with i hi
  constructor
  · intro k
    rw [coeff_liftWord]
    exact hi _ (IsUltrametricDist.norm_intCast_le_one _ _)
  · intro n
    rw [coeff_expand_liftWord]
    exact hi _ (IsUltrametricDist.norm_intCast_le_one _ _)

variable [CompleteSpace F]

/-- Arbitrarily large numbers of words at a given degree do not affect
the estimate in an ultrametric field. -/
theorem summable_trace (hx : x.Small)
    (hw : Tendsto (fun i => (w i).degree + (w i).len) cofinite atTop)
    (a : ι → F) (ha : ∀ i, ‖a i‖ ≤ 1) :
    Summable (fun i => a i * (w i).traceProduct x) := by
  classical
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have hf := eventually_cofinite.mp (uniform hx hw ε hε)
  refine ⟨hf.toFinset, ?_⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_left]
    rintro ⟨he,hd⟩
    rw [Finset.sum_insert hi]
    have hin := mt (hf.mem_toFinset (a := i)).mpr he
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((not_not.mp hin) _ (ha i)) (ih hd))

open TraceWord

/-- Coefficient evaluation is summable for arbitrary integer data on the
rooted words, including the full Laurent and Taylor coefficient tables. -/
theorem summable_words (hx : x.Small) (a : Index → ℤ) :
    Summable (fun i => (a i : F) * (index i).traceProduct x) :=
  summable_trace hx degree_proper _ (fun _ => IsUltrametricDist.norm_intCast_le_one F _)

/-- Flat summation agrees with summing first in the three slow degrees,
then over rooted words, then over the trace length. -/
theorem sum_words (hx : x.Small) (a : Index → ℤ) (l : F) :
    HasSum (fun i => (a i : F) * (index i).traceProduct x) l ↔
    HasSum (fun n => ∑ r : Rooted n, ∑' d : Fin 3 → ℕ,
      (a ⟨n,r,d⟩ : F) * (index ⟨n,r,d⟩).traceProduct x) l := by
  let f (i : Index) := (a i : F) * (index i).traceProduct x
  have h : Summable f := summable_words hx a
  have he (n : ℕ) : ∑' b : Rooted n × (Fin 3 → ℕ), f ⟨n,b⟩ =
      ∑ r : Rooted n, ∑' d : Fin 3 → ℕ, f ⟨n,r,d⟩ := by
    rw [(h.sigma_factor n).tsum_prod, tsum_fintype]
  have hh := h.sigma
  simp_rw [he] at hh
  change HasSum f l ↔ HasSum (fun n => ∑ r : Rooted n, ∑' d : Fin 3 → ℕ, f ⟨n,r,d⟩) l
  rw [h.hasSum_iff, hh.hasSum_iff, h.tsum_sigma]
  simp_rw [he]

end Turns.Precision

