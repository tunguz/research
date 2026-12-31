import Turns.ReversalProjectionInfinity
import Turns.ReversalDecayEuler
import Turns.ReversalDecayFactors
import Mathlib.Tactic.LinearCombination

/-!
# Reading the first two principal coefficients at a moving pole

Compute two tests at infinity on Euler derivatives. The denominator stays intact
throughout, so no cancellation of nonunit factors or division by a pole order
is required. In particular the calculation also works over rings with torsion.
-/
noncomputable section
namespace Turns.ReversalMixed.Match

open scoped Polynomial PowerSeries
open Turns.Decay Turns.Decay.PoleGroup Turns.Projection

variable {R : Type*} [CommRing R]

section
open PowerSeries

private theorem derivative_eq {α a : R} {f : R⟦X⟧} {n : ℕ} (hn : 0 < n)
    (hf : f * (1 - C α * X)^n = C a) :
    X * derivative f * (1-C α*X)^(n+1) = C ((n:R)*a*α)*X := by
  have hd := congrArg (fun z => derivative z) hf
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_C,
    derivative_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    mul_zero, add_zero, mul_one, zero_sub] at hd
  rw [map_mul, map_mul, map_natCast]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hd hf ⊢
  linear_combination X*(1-C α*X)*hd + ((↑(m+1:ℕ)):R⟦X⟧)*C α*X*hf

end

variable (G : PoleGroup R) [Nontrivial R]

section
open Polynomial

private theorem degree_unit_factor {α : R} (hα : IsUnit α) :
    (factor α).natDegree = 1 := by
  unfold factor
  rw [natDegree_sub_eq_right_of_natDegree_lt (by
    rw [natDegree_one, natDegree_C_mul_X α hα.ne_zero]; decide), natDegree_C_mul_X α hα.ne_zero]

private theorem reverse_unit_factor {α : R} (hα : IsUnit α) :
    (factor α).reverse = X - C α := by
  rw [Polynomial.reverse, degree_unit_factor hα]
  unfold factor
  rw [reflect_sub, ← map_one (C : R →+* R[X]), reflect_C, map_one, pow_one, one_mul,
    ← pow_one (X : R[X]), reflect_C_mul_X_pow, revAt_le le_rfl, Nat.sub_self,
    pow_zero, mul_one, pow_one]

private theorem reverse_unit_pow {α : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    (n : ℕ) : (factor α ^ n).reverse = (X - C α)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Polynomial.reverse,natDegree_one,← map_one (C : R →+* R[X]),
      reflect_C,pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,reverse_mul
      ((G.lead _ (G.pole.pow_mem hp n)).mul (G.lead _ hp)).ne_zero,ih,reverse_unit_factor hα]

private theorem reflected {α b : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    {u : R⟦X⟧} {n : ℕ} (hn : 0<n)
    (hu : u * (1 - PowerSeries.C α * PowerSeries.X)^(n+1) = PowerSeries.C b * PowerSeries.X) :
    u ∈ G.split.ambient ∧ G.test u * (PowerSeries.X - PowerSeries.C α)^(n+1) =
      PowerSeries.C b * PowerSeries.X^n := by
  have hp' := G.pole.pow_mem hp (n+1)
  have hdeg : (factor α ^ (n+1)).natDegree = n+1 := by
    rw [natDegree_pow' ((G.lead _ hp).pow _).ne_zero,degree_unit_factor hα,Nat.mul_one]
  have he : u * ↑(factor α ^ (n+1)) = ↑(C b * X : R[X]) := by
    rw [factor,coe_pow,coe_sub,coe_one,coe_mul,coe_C,coe_X,coe_mul,coe_C,coe_X]
    exact hu
  have hproper : Proper (factor α ^ (n+1)) u := by
    refine ⟨C b * X,he,degree_lt_degree ?_⟩
    exact (natDegree_C_mul_le b X).trans_lt (by rw [natDegree_X,hdeg]; omega)
  obtain ⟨g,hg⟩ := Mirror.exists_of_proper hproper (G.lead _ hp')
  have hl := G.left_iff.mpr ⟨_,hp',hproper⟩
  have ha := G.split.lmem hl
  have ht := G.test_unique ha (show G.Test u g from
    ⟨_,hp', by rw [G.part_left hl]; exact hg⟩)
  refine ⟨ha,?_⟩
  obtain ⟨q,hq,_,hr⟩ := hg
  have hq' := coe_inj.mp (hq.symm.trans he)
  rw [hq',reverse_unit_pow G hα hp, hdeg, coe_pow, coe_sub, coe_X, coe_C] at hr
  rw [ht,hr,← pow_one (X : R[X]),reflect_C_mul_X_pow,
    revAt_le (Nat.le_add_left 1 n),Nat.add_sub_cancel,coe_mul,coe_C,coe_pow,coe_X]

end

open PowerSeries

omit [Nontrivial R] in
private theorem coeffs {α a : R} (hα : IsUnit α) {g : R⟦X⟧} {n : ℕ}
    (hz : constantCoeff g = 0)
    (he : g * (X-C α)^(n+1) = C ((n:R)*a*α) * X^n) :
    α * coeff 1 g = (if n=1 then a else 0) ∧
    2 * (α * coeff 1 g) - α^2 * coeff 2 g = (if n=2 then 2*a else 0) := by
  have h1 := congrArg (coeff 1) he
  have h2 := congrArg (coeff 2) he
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_C_mul_X_pow] at h1 h2
  simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff,hz] at h1 h2
  by_cases h : n=1
  · subst n
    have hc : coeff 1 ((X - C α)^((1:ℕ)+1)) = - (2*α) := by
      rw [show 1+1=2 from rfl, pow_two,coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ]
      ring
    rw [hc] at h2
    norm_num at h1 h2 ⊢
    constructor
    · apply hα.mul_left_cancel
      linear_combination h1
    · linear_combination -h2
  simp [Ne.symm h] at h1
  have hzero : coeff 1 g = 0 := (hα.neg.pow (n+1)).mul_left_eq_zero.mp h1
  rw [hzero] at h2
  simp only [h,hzero,mul_zero,ite_false,zero_sub,true_and]
  by_cases h' : n=2
  · subst n
    norm_num at h2 ⊢
    apply hα.mul_left_cancel
    linear_combination h2
  simp [Ne.symm h'] at h2
  have hz' : coeff 2 g = 0 := (hα.neg.pow (n+1)).mul_left_eq_zero.mp h2
  simp [h',hz']

/-- Infinity-coordinate tests for a single principal fraction. -/
theorem fraction {α a : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    {f : R⟦X⟧} {n : ℕ} (hn : 0 < n) (hf : f * (1-C α*X)^n = C a) :
    α * coeff 1 (G.test (X * derivative f)) = (if n=1 then a else 0) ∧
    2 * (α * coeff 1 (G.test (X * derivative f))) -
      α^2 * coeff 2 (G.test (X * derivative f)) = (if n=2 then 2*a else 0) := by
  obtain ⟨ha,he⟩ := reflected G hα hp hn (derivative_eq hn hf)
  exact coeffs hα (G.test_constant ha) he

/-- Ambient membership for the Euler derivative of a single pole. -/
theorem fraction_mem {α a : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    {f : R⟦X⟧} {n : ℕ} (hn : 0 < n) (hf : f * (1-C α*X)^n = C a) :
    X * derivative f ∈ G.split.ambient :=
  (reflected G hα hp hn (derivative_eq hn hf)).1

/-- The regular part and all pole orders above two disappear in both tests. -/
theorem fraction_sum {α : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    {r : R⟦X⟧} (hr : r ∈ G.split.right)
    {N : ℕ} {f : ℕ → R⟦X⟧} {a : ℕ → R}
    (hf : ∀ i ∈ Finset.range (N+2), f i * (1-C α*X)^(i+1) = C (a i)) :
    let z := G.test (X * derivative (r + ∑ i ∈ Finset.range (N+2), f i))
    α * coeff 1 z = a 0 ∧
    2 * (α * coeff 1 z) - α^2 * coeff 2 z = 2*a 1 := by
  let s := Finset.range (N+2)
  have ht (i) (hi : i ∈ s) := fraction G hα hp (Nat.succ_pos i) (hf i hi)
  have hm (i) (hi : i ∈ s) := fraction_mem G hα hp (Nat.succ_pos i) (hf i hi)
  have hu := G.right_euler hr
  dsimp only
  rw [map_add,map_sum,mul_add,Finset.mul_sum,
    G.test_add (G.split.rmem hu) (G.split.ambient.sum_mem hm),
    G.test_right hu,zero_add,G.test_sum hm, map_sum,map_sum,Finset.mul_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  constructor
  · rw [Finset.sum_eq_single_of_mem 0 (show 0 ∈ s by simp [s])]
    · simpa using (ht 0 (by simp [s])).1
    · intro i hi h
      simpa [h] using (ht i hi).1
  · rw [Finset.sum_eq_single_of_mem 1 (show 1 ∈ s by simp [s])]
    · simpa using (ht 1 (by simp [s])).2
    · intro i hi h
      simpa [h] using (ht i hi).2

end Turns.ReversalMixed.Match
