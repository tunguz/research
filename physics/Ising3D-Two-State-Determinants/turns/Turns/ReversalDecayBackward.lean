import Turns.DecayRuns
import Mathlib.RingTheory.AdjoinRoot

/-!
# Backward propagation for a unit quadratic coefficient

The argument works independently at every ideal precision. A monic
quadratic adjoins a straight label injectively even if its roots coincide.
When the product is a unit, both labels are units. This reduces all
shifted opposite-ray pairs to finite linear combinations of the run
pairs in `DecayRuns`. The latter have rational functions bounded at
infinity, so decay forces every positive coefficient to vanish.
-/

noncomputable section
namespace Turns.Decay.Backward

open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficientwise product, encoding the equal-displacement constraint. -/
def pair (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n f * coeff n g

private theorem pair_comm (f g : R⟦X⟧) : pair f g = pair g f := by
  simp only [pair, mul_comm]

private theorem pair_add (f g h : R⟦X⟧) : pair (f+g) h = pair f h + pair g h := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [pair, coeff_mk, map_add, add_mul]

private theorem pair_scale (a : R) (f g : R⟦X⟧) :
    pair (C a * f) g = C a * pair f g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [pair, coeff_mk, coeff_C_mul, mul_assoc]

/-- Linear span of the finite lists of straight runs with unit labels. -/
private inductive Represents : R⟦X⟧ → Prop
  | base (l : List R) (h : ∀ a ∈ l, IsUnit a) : Represents (runs l)
  | add (f g : R⟦X⟧) (hf : Represents f) (hg : Represents g) : Represents (f + g)
  | scalar (a : R) (f : R⟦X⟧) (hf : Represents f) : Represents (C a * f)

private theorem Represents.one : Represents (1 : R⟦X⟧) := by
  simpa [runs] using Represents.base ([] : List R) (by simp)

private theorem Represents.run_mul {u : R} (hu : IsUnit u) {f : R⟦X⟧} (hf : Represents f) :
    Represents (run u * f) := by
  induction hf with
  | base l h =>
    rw [← runs_cons]
    exact .base _ (List.forall_mem_cons.mpr ⟨hu,h⟩)
  | add f g _ _ ih ig =>
    rw [mul_add]
    exact .add _ _ ih ig
  | scalar a f _ ih =>
    rw [mul_left_comm]
    exact .scalar _ _ ih

private theorem Represents.unshifted {u : R} (hu : IsUnit u) {f : R⟦X⟧}
    (hf : Represents f) : Represents (invOfUnit (1 - C u * X) 1 * f) := by
  have he : invOfUnit (1 - C u * X) 1 = 1 + C u * run u := by
    have h : IsUnit (1 - C u * X) := isUnit_iff_constantCoeff.mpr (by simp)
    apply h.mul_left_cancel
    rw [mul_invOfUnit _ _ (by simp), mul_add, mul_one, mul_left_comm,
      mul_comm _ (run _), run_mul_denom, sub_add_cancel]
  rw [he, add_mul, one_mul, mul_assoc]
  exact .add _ _ hf (.scalar _ _ (run_mul hu hf))

private theorem Represents.shifted {u : R} (hu : IsUnit u) {f : R⟦X⟧}
    (hf : Represents f) {i : ℕ} (hi : i ≤ 1) :
    Represents (X ^ i * invOfUnit (1 - C u * X) 1 * f) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [pow_zero, one_mul]
    exact unshifted hu hf
  · rw [pow_one]
    exact run_mul hu hf

private theorem Represents.bounded {f g : R⟦X⟧} (hf : Represents f) (hg : Represents g) :
    BoundedAtInfinity (pair f g) := by
  induction hf with
  | base l h =>
    rw [pair_comm]
    induction hg with
    | base k h' => exact paired_bounded h' h
    | add f g _ _ ih ig =>
      rw [pair_add]
      exact ih.add ig
    | scalar a f _ ih =>
      rw [pair_scale]
      exact (BoundedAtInfinity.constant a).mul ih
  | add f g _ _ ih ig =>
    rw [pair_add]
    exact ih.add ig
  | scalar a f _ ih =>
    rw [pair_scale]
    exact (BoundedAtInfinity.constant a).mul ih

/-- Quadratic straight factor F(U). -/
def F (a d : R) : R⟦X⟧ := 1 - C a * X + C d * X^2

private theorem Represents.repeated {a d u v : R} (ha : a = u+v) (hd : d = u*v)
    (hu : IsUnit u) (hv : IsUnit v) {H : R⟦X⟧} (hH : H * F a d = 1)
    (j k : ℕ) (hk : k ≤ 2*j) : Represents (X^k * H^j) := by
  have h : H = invOfUnit (1 - C u * X) 1 * invOfUnit (1 - C v * X) 1 := by
    have he : F a d = (1 - C u * X) * (1 - C v * X) := by
      rw [F, ha, hd, map_add, map_mul]
      ring
    have hunit : IsUnit (F a d) := isUnit_iff_constantCoeff.mpr (by simp [F])
    apply hunit.mul_right_cancel
    rw [hH, he, mul_mul_mul_comm, invOfUnit_mul _ _ (by simp), invOfUnit_mul _ _ (by simp),
      one_mul]
  induction j generalizing k with
  | zero =>
    rw [show k = 0 by omega, pow_zero, pow_zero, mul_one]
    exact .one
  | succ j ih =>
    have h₀ := ih (k-2) (by omega)
    have h₁ := shifted hv h₀ (i := min (k-1) 1) (by omega)
    have h₂ := shifted hu h₁ (i := min k 1) (by omega)
    have eq : X^k * H^(j+1) = X^(min k 1) * invOfUnit (1 - C u * X) 1 *
        (X^(min (k-1) 1) * invOfUnit (1 - C v * X) 1 * (X^(k-2) * H^j)) := by
          conv_lhs =>
            rw [show k = min k 1 + min (k-1) 1 + (k-2) by omega, pow_add, pow_add, pow_succ]
          rw [h]
          ring
    exact eq.symm ▸ h₂

/-- Fixed-shift single-axis contribution from a pair of powers of F⁻¹. -/
def shifted (H : R⟦X⟧) (j k l : ℕ) : R⟦X⟧ :=
  pair (X^k * H^j) (X^l * H^j)

theorem shifted_map (φ : R →+* S) (H : R⟦X⟧) (j k l : ℕ) :
    PowerSeries.map φ (shifted H j k l) = shifted (PowerSeries.map φ H) j k l := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [shifted, shifted, pair, pair, coeff_map, coeff_mk, coeff_mk, map_mul, ← coeff_map,
    ← coeff_map]
  simp only [map_mul, map_pow, map_X]

theorem shifted_bounded {a d u v : R} (ha : a = u+v) (hd : d = u*v)
    (hu : IsUnit u) (hv : IsUnit v) {H : R⟦X⟧} (hH : H * F a d = 1)
    (j k l : ℕ) (hk : k ≤ 2*j) (hl : l ≤ 2*j) :
    BoundedAtInfinity (shifted H j k l) :=
  (Represents.repeated ha hd hu hv hH j k hk).bounded
    (Represents.repeated ha hd hu hv hH j l hl)

open scoped Polynomial

/-- Adjoining a label uses the monic characteristic polynomial. -/
def characteristic (a d : R) : R[X] :=
  Polynomial.C 1 * Polynomial.X^2 + Polynomial.C (-a) * Polynomial.X + Polynomial.C d

theorem characteristic_injective [Nontrivial R] (a d : R) :
    Function.Injective (AdjoinRoot.of (characteristic a d)) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos
  · exact Polynomial.leadingCoeff_quadratic one_ne_zero
  · rw [characteristic, Polynomial.degree_quadratic one_ne_zero]
    exact zero_lt_two

theorem split (a d : R) (hd : IsUnit d) :
    let F := characteristic a d
    let φ := AdjoinRoot.of F
    ∃ u v : AdjoinRoot F, φ a = u + v ∧ φ d = u*v ∧ IsUnit u ∧ IsUnit v := by
  intro p φ
  let u := AdjoinRoot.root p
  have hs : u^2 - φ a*u + φ d = 0 := by
    have h := AdjoinRoot.eval₂_root p
    change Polynomial.eval₂ φ u
      (Polynomial.C 1 * Polynomial.X^2 + Polynomial.C (-a) * Polynomial.X + Polynomial.C d) = 0 at h
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_neg, map_one, one_mul, map_neg, neg_mul,
      sub_eq_add_neg] using h
  have hm : φ d = u * (φ a - u) := by linear_combination hs
  have huu : IsUnit (u * (φ a - u)) := hm ▸ hd.map φ
  exact ⟨u, φ a - u, by ring, hm, isUnit_of_mul_isUnit_left huu, isUnit_of_mul_isUnit_right huu⟩

theorem map_inverse {a d : R} {H : R⟦X⟧} (hH : H * F a d = 1) (φ : R →+* S) :
    PowerSeries.map φ H * F (φ a) (φ d) = 1 := by
  simpa only [F, map_mul, map_add, map_sub, map_one, map_pow, map_C, map_X] using
    congrArg (PowerSeries.map φ) hH

variable {ι : Type*} [Fintype ι]

/-- One monomial of the j-th perturbation power. Each ray has at most
two rows in the original determinant, hence at most 2j selections. -/
structure Term (ι : Type*) where
  j : ℕ
  r : ι → ℕ
  s : ι → ℕ
  hr : ∀ i, r i ≤ 2*j
  hs : ∀ i, s i ≤ 2*j

def Term.series (t : Term ι) (H : R⟦X⟧) : R⟦X⟧ :=
  ∏ i, shifted H t.j (t.r i) (t.s i)

theorem Term.series_map (t : Term ι) (φ : R →+* S) (H : R⟦X⟧) :
    PowerSeries.map φ (t.series H) = t.series (PowerSeries.map φ H) := by
  simp only [series, map_prod, shifted_map]

theorem Term.series_bounded (t : Term ι) {a d u v : R} (ha : a = u+v) (hd : d = u*v)
    (hu : IsUnit u) (hv : IsUnit v) {H : R⟦X⟧} (hH : H * F a d = 1) :
    BoundedAtInfinity (t.series H) :=
  BoundedAtInfinity.prod (fun i _ ↦
    shifted_bounded ha hd hu hv hH t.j _ _ (t.hr i) (t.hs i))

variable {α : Type*}

/-- At each precision the finite sum is determined by its constant
coefficient as soon as its Taylor coefficients vanish eventually. -/
theorem constant_of_terms {a d : R} (hd : IsUnit d) {H : R⟦X⟧} (hH : H * F a d = 1)
    {s : Finset α} {w : α → R} {A : α → Term ι}
    {f : R⟦X⟧} (hf : FiniteTail f)
    (he : f = ∑ i ∈ s, C (w i) * (A i).series H) :
    f = C (constantCoeff f) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  let φ := AdjoinRoot.of (characteristic a d)
  obtain ⟨u,v,ha,hd',hu,hv⟩ := split a d hd
  let g := PowerSeries.map φ f
  have hb : BoundedAtInfinity g := by
    simp only [g, he, map_sum, map_mul, map_C, Term.series_map]
    refine BoundedAtInfinity.sum fun i _ ↦ (BoundedAtInfinity.constant _).mul ?_
    exact (A i).series_bounded ha hd' hu hv (map_inverse hH φ)
  have htail : FiniteTail g := by
    obtain ⟨N,hN⟩ := hf
    exact ⟨N, fun n hn ↦ by rw [show g = _ from rfl, coeff_map, hN n hn, map_zero]⟩
  obtain ⟨p,q,hpq,hle,hunit⟩ := hb
  have hc := constant_of_finiteTail htail hpq hle hunit
  refine PowerSeries.ext fun n ↦ characteristic_injective a d ?_
  change φ (coeff n f) = φ (coeff n (C (constantCoeff f)))
  rw [← coeff_map, ← coeff_map, map_C, ← coeff_zero_eq_constantCoeff_apply, ← coeff_map]
  change coeff n g = coeff n (C (coeff 0 g))
  rw [coeff_zero_eq_constantCoeff_apply, ← hc]

/-- Sum for one perturbation degree after expanding its numerator. -/
def level (H : R⟦X⟧) (s : Finset α) (w : α → R) (A : α → Term ι) : R⟦X⟧ :=
  ∑ i ∈ s, C (w i) * (A i).series H

/-- A single tail cutoff for the scalar weights controls every Taylor
coefficient. The number of monomials in one level and their shifts need
no uniform bounds across levels. -/
theorem zero_of_levels {I : Ideal R} [IsHausdorff I R]
    {a d : R} (hd : IsUnit d) {H : R⟦X⟧} (hH : H * F a d = 1)
    {s : ℕ → Finset α} {w : ℕ → α → R} {A : ℕ → α → Term ι}
    {f : R⟦X⟧} (hf : Decays I f) (hc : constantCoeff f = 0)
    (hw : ∀ b : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∀ i ∈ s j, w j i ∈ I ^ b)
    (he : ∀ n, HasAdicSum I (fun j ↦ coeff n (level H (s j) (w j) (A j))) (coeff n f)) :
    f = 0 := by
  apply zero_of_rational_reductions hf hc
  intro b
  let φ := Ideal.Quotient.mk (I ^ b)
  obtain ⟨N,hN⟩ := hw b
  have e : PowerSeries.map φ f = PowerSeries.map φ
      (∑ j ∈ Finset.range N, level H (s j) (w j) (A j)) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_map, coeff_map, map_sum]
    symm
    apply (he n).at_cutoff
    intro j hj
    rw [level, map_sum]
    refine (I ^ b).sum_mem fun i hi ↦ ?_
    rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (hN j hj i hi)
  have hp := constant_of_terms (hd.map φ) (map_inverse hH φ)
    (s := (Finset.range N).sigma (α := fun _ ↦ α) s)
    (w := fun z ↦ φ (w z.1 z.2)) (A := fun z ↦ A z.1 z.2)
    (hf.reduce b) (by
      rw [show Ideal.Quotient.mk (I ^ b) = φ from rfl, e, Finset.sum_sigma]
      simp only [level, map_sum, map_mul, map_C, Term.series_map])
  rw [hp]
  exact BoundedAtInfinity.constant _

/-- The logarithmic loss d'·(1+⌊log₃ j⌋) in the numerator weights is
permitted. In particular there is no common ramification bound assumption. -/
theorem zero_of_log_bound {I : Ideal R} [IsHausdorff I R]
    {a d : R} (hd : IsUnit d) {H : R⟦X⟧} (hH : H * F a d = 1)
    {s : ℕ → Finset α} {w : ℕ → α → R} {A : ℕ → α → Term ι}
    {f : R⟦X⟧} (hf : Decays I f) (hc : constantCoeff f = 0)
    (e : ℕ) (hw : ∀ j, ∀ i ∈ s j, w j i ∈ I ^ (j - e * (1 + Nat.log 3 j)))
    (he : ∀ n, HasAdicSum I (fun j ↦ coeff n (level H (s j) (w j) (A j))) (coeff n f)) :
    f = 0 := by
  refine zero_of_levels hd hH hf hc ?_ he
  intro b
  obtain ⟨N,hN⟩ := log_cutoff e b
  exact ⟨N, fun j hj i hi ↦
    Ideal.pow_le_pow_right (Nat.le_sub_of_add_le (hN j hj)) (hw j i hi)⟩

end Turns.Decay.Backward
