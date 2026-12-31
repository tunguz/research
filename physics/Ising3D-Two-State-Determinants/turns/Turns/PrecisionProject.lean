import Turns.DecayDerivative
import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Projection of a uniformly small Laurent tail

For an arbitrary ultrametric field, the coefficients after expanding at
τ = 1 − X have the same strict uniform bounds as the Laurent coefficients.
A Taylor tail bound already controls every negative Laurent degree, by
subtracting the Taylor truncation. This makes one summand cutoff sufficient
for all pole orders, without choosing a uniformizer or assuming completeness.
-/

noncomputable section
namespace Turns.Precision

open Filter IsUltrametricDist Topology
open scoped LaurentPolynomial PowerSeries Polynomial

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

private def integral (F : Type*) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := norm_one.le
  zero_mem' := norm_zero.trans_le zero_le_one
  add_mem' {x y} hx hy := (norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := (norm_neg x).trans_le hx
  mul_mem' {x y} hx hy := (norm_mul x y).trans_le
    ((mul_le_of_le_one_right (norm_nonneg x) hy).trans hx)

private def small (F : Type*) [NormedField F] [IsUltrametricDist F] : Ideal (integral F) where
  carrier := {x | ‖(x : F)‖ < 1}
  zero_mem' := show ‖(0 : F)‖ < 1 by simp
  add_mem' {x y} hx hy := (norm_add_le_max (x : F) (y : F)).trans_lt (max_lt hx hy)
  smul_mem' x y hy := (norm_mul (x : F) (y : F)).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg (y : F)) x.property).trans_lt hy)

private theorem small_expand {f : F[T;T⁻¹]} (h : ∀ k : ℤ, ‖f.coeff k‖ < 1) (n : ℕ) :
    ‖PowerSeries.coeff n (Decay.expand f)‖ < 1 := by
  let c (k : ℤ) : integral F := ⟨f.coeff k, (h k).le⟩
  have hc (k : ℤ) (hck : c k ≠ 0) : k ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff]
    exact fun he => hck (Subtype.ext he)
  let p : (integral F)[T;T⁻¹] :=
    AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support c hc)
  have he : AddMonoidAlgebra.mapRingHom ℤ (integral F).subtype p = f := by
    refine LaurentPolynomial.ext fun k => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    rfl
  have hp (k : ℤ) : p.coeff k ∈ small F := h k
  rw [← he, Decay.expand_map, PowerSeries.coeff_map]
  exact Decay.expand_mem hp n

private theorem small_of_expand {f : F[T;T⁻¹]}
    (h : ∀ n, ‖PowerSeries.coeff n (Decay.expand f)‖ < 1) (k : ℤ) :
    ‖f.coeff k‖ < 1 := by
  let g : (integral F)⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n (Decay.expand f), (h n).le⟩
  have hg : PowerSeries.map (integral F).subtype g = Decay.expand f := by
    ext n
    unfold g
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  obtain ⟨p, hp⟩ := Decay.lift_of_expand hg
  have hm : Decay.expand p = g := by
    refine PowerSeries.ext fun n => Subtype.ext ?_
    change (integral F).subtype (PowerSeries.coeff n (Decay.expand p)) =
      (integral F).subtype (PowerSeries.coeff n g)
    rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, ← Decay.expand_map, hp, hg]
  have hz : AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (small F)) p = 0 := by
    apply Decay.expand_injective
    rw [Decay.expand_map, hm, map_zero]
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    unfold g
    rw [PowerSeries.coeff_mk]
    exact h n
  rw [← hp, AddMonoidAlgebra.coeff_mapRingHom]
  change p.coeff k ∈ small F
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← AddMonoidAlgebra.coeff_mapRingHom, hz]
  rfl

omit [IsUltrametricDist F] in
private theorem scale_coeff (a : F) (f : F[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C a * f).coeff k = a * f.coeff k :=
  AddMonoidAlgebra.coeff_single_zero_mul f a k

omit [IsUltrametricDist F] in
private theorem scale_expand (a : F) (f : F[T;T⁻¹]) (n : ℕ) :
    PowerSeries.coeff n (Decay.expand (LaurentPolynomial.C a * f)) =
      a * PowerSeries.coeff n (Decay.expand f) := by
  rw [map_mul, Decay.expand, LaurentPolynomial.eval₂_C, PowerSeries.coeff_C_mul]

/-- A single bound on the Laurent coefficients controls every Taylor coefficient. -/
theorem norm_expand_lt {f : F[T;T⁻¹]} {ε : ℝ} (he : 0 < ε)
    (h : ∀ k : ℤ, ‖f.coeff k‖ < ε) (n : ℕ) : ‖PowerSeries.coeff n (Decay.expand f)‖ < ε := by
  by_contra! hn
  let a := PowerSeries.coeff n (Decay.expand f)
  have ha : 0 < ‖a‖ := he.trans_le hn
  have hp : ∀ k : ℤ, ‖(LaurentPolynomial.C a⁻¹ * f).coeff k‖ < 1 := by
    intro k
    rw [scale_coeff, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one]
    exact (h k).trans_le hn
  have hbad := small_expand hp n
  rw [scale_expand, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one] at hbad
  exact lt_irrefl _ hbad

/-- The converse bound uses reduction modulo the open unit ball after scaling. -/
theorem norm_coeff_lt {f : F[T;T⁻¹]} {ε : ℝ} (he : 0 < ε)
    (h : ∀ n, ‖PowerSeries.coeff n (Decay.expand f)‖ < ε) (k : ℤ) : ‖f.coeff k‖ < ε := by
  by_contra! hk
  let a := f.coeff k
  have ha : 0 < ‖a‖ := he.trans_le hk
  have hp : ∀ n, ‖PowerSeries.coeff n (Decay.expand (LaurentPolynomial.C a⁻¹ * f))‖ < 1 := by
    intro n
    rw [scale_expand, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one]
    exact (h n).trans_le hk
  have hbad := small_of_expand hp k
  rw [scale_coeff, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one] at hbad
  exact lt_irrefl _ hbad

/-- Only the Taylor tail is needed for a negative Laurent coefficient.
The threshold in the Taylor index is allowed to depend on the precision. -/
theorem norm_principal_lt {f : F[T;T⁻¹]} {ε : ℝ} (he : 0 < ε)
    {N : ℕ} (h : ∀ n ≥ N, ‖PowerSeries.coeff n (Decay.expand f)‖ < ε)
    {k : ℤ} (hk : k < 0) : ‖f.coeff k‖ < ε := by
  let p := PowerSeries.trunc N (Decay.expand f)
  let q := (p.comp (1 - Polynomial.X)).toLaurent
  have hq : q.coeff k = 0 := by
    unfold q
    rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
    rintro hm
    obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hm
    exact hk.not_ge (Int.natCast_nonneg n)
  have hsmall : ∀ n, ‖PowerSeries.coeff n (Decay.expand (f - q))‖ < ε := by
    intro n
    unfold q p
    rw [map_sub, Decay.expand_toLaurent, Decay.reflect_twice, map_sub,
      Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split
    · rwa [sub_self, norm_zero]
    · rw [sub_zero]
      exact h n (by omega)
  have h' := norm_coeff_lt he hsmall k
  rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hq, sub_zero] at h'

variable {ι : Type*}

private theorem norm_small_sum {ε : ℝ} (he : 0 < ε) {g : ι → F} (s : Finset ι)
    (h : ∀ i ∈ s, ‖g i‖ < ε) : ‖∑ i ∈ s, g i‖ < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Coefficientwise convergence upgrades to one cutoff for all Taylor indices.
The proof uses closedness of open balls in an ultrametric field. -/
theorem uniform_approximation {f : ι → F[T;T⁻¹]} {L : ℕ → F}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ k : ℤ, ‖(f i).coeff k‖ < ε)
    (hs : ∀ n, HasSum (fun i => PowerSeries.coeff n (Decay.expand (f i))) (L n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ n : ℕ,
      ‖L n - PowerSeries.coeff n (Decay.expand (∑ i ∈ s, f i))‖ < ε := by
  classical
  let bad := (eventually_cofinite.mp (hu ε he)).toFinset
  filter_upwards [eventually_ge_atTop bad] with s hbad
  intro n
  let g (i : ι) := PowerSeries.coeff n (Decay.expand (f i))
  have hx : L n - ∑ i ∈ s, g i ∈ Metric.ball (0 : F) ε := by
    have h : Tendsto (fun t : Finset ι => ∑ i ∈ t, g i) atTop (𝓝 (L n)) := hs n
    apply (IsUltrametricDist.isClosed_ball 0 ε).mem_of_tendsto (h.sub_const (∑ i ∈ s, g i))
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [Metric.mem_ball, dist_zero_right, ← Finset.sum_sdiff_eq_sub hst]
    apply norm_small_sum he
    intro i hi
    apply norm_expand_lt he
    by_contra h
    apply (Finset.mem_sdiff.mp hi).2
    apply hbad
    exact (Set.Finite.mem_toFinset _).mpr h
  simpa only [Metric.mem_ball, dist_zero_right, map_sum, g] using hx

/-- Every negative Laurent coefficient has sum zero. The same partial-sum
cutoff suffices for all negative indices. -/
theorem project_uniform {f : ι → F[T;T⁻¹]} {L : ℕ → F}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ k : ℤ, ‖(f i).coeff k‖ < ε)
    (hs : ∀ n, HasSum (fun i => PowerSeries.coeff n (Decay.expand (f i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ k : ℤ, k < 0 → ‖∑ i ∈ s, (f i).coeff k‖ < ε := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hd ε he
  filter_upwards [uniform_approximation hu hs he] with s h
  intro k hk
  rw [← Finset.sum_apply', ← AddMonoidAlgebra.coeff_sum]
  apply norm_principal_lt he (N := N) _ hk
  intro n hn
  let c := PowerSeries.coeff n (Decay.expand (∑ i ∈ s, f i))
  have hl : ‖L n‖ < ε := by simpa using hN n hn
  have hc : ‖-(L n - c)‖ < ε := by rw [norm_neg]; exact h n
  have hlt := (norm_add_le_max _ _).trans_lt (max_lt hl hc)
  simpa only [← sub_eq_add_neg, sub_sub_cancel] using hlt

/-- Uniform smallness of Laurent terms and decay of the summed Taylor
expansion force each pole to vanish, including an unbounded set of pole orders. -/
theorem project_zero {f : ι → F[T;T⁻¹]} {L : ℕ → F}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ k : ℤ, ‖(f i).coeff k‖ < ε)
    (hs : ∀ n, HasSum (fun i => PowerSeries.coeff n (Decay.expand (f i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) {k : ℤ} (hk : k < 0) :
    HasSum (fun i => (f i).coeff k) 0 := by
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, (f i).coeff k) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [project_uniform hu hs hd he] with s h
  rw [dist_zero_right]
  exact h k hk

end Turns.Precision
