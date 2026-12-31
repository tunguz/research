import Turns.PrecisionProject
import Turns.Pressure
import Turns.ReversalStraightForms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Defs

/-!
# Projection of the divided derivative on the straight scale

The variables are D, e, V, B, q, ρ in that order. At a monomial d the
regular-at-zero part of the divided derivative is a Laurent polynomial in
τ = 1 − x. Removing pure negative powers of x has no effect on its principal
part at τ = 0. We require integrality of its Taylor coefficients and the
matching coefficient sums. We deduce a single convergence cutoff for all
Laurent indices, integrality of k Sₖ, and vanishing of Sₖ in every degree.
-/

noncomputable section
namespace Turns.Reversal.Straight

open Filter Topology IsUltrametricDist Finset
open scoped LaurentPolynomial PowerSeries

abbrev Exp := Fin 6 → ℕ
abbrev Point (K : Type*) := Fin 6 → K

def degree (d : Exp) := ∑ i, d i

def wt (i : Fin 6) : ℕ := if i < 3 then 2 else if i < 5 then 1 else 0

def weight (d : Exp) := ∑ i, wt i * d i

variable {K : Type*} [NormedField K]

def mono (x : Point K) (d : Exp) := ∏ i, (x i) ^ (d i)

def Small (x : Point K) : Prop := ∀ i, ‖x i‖ < 1

def Bounded (x : Point K) (t : ℝ) : Prop := ∀ i, ‖x i‖ ≤ t ^ wt i

theorem mono_norm (x : Point K) (d : Exp) :
    ‖mono x d‖ = ∏ i, ‖x i‖ ^ d i := by
  simp only [mono, norm_prod, norm_pow]

theorem mono_le {x : Point K} {t : ℝ} (hb : Bounded x t) (d : Exp) :
    ‖mono x d‖ ≤ t ^ weight d := by
  rw [mono_norm, weight, ← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
  intro i _
  rw [pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb i) _

theorem mono_lt {x : Point K} {t : ℝ} (ht : 0 < t) (hb : Bounded x t)
    {d : Exp} {i : Fin 6} (hi : d i ≠ 0) (hs : ‖x i‖ < t ^ wt i) :
    ‖mono x d‖ < t ^ weight d := by
  by_cases hz : mono x d = 0
  · rw [hz, norm_zero]
    exact pow_pos ht _
  rw [mono_norm, weight, ← prod_pow_eq_pow_sum]
  apply prod_lt_prod₀
  · intro j hj
    rw [← norm_pow]
    apply norm_pos_iff.mpr
    exact (Finset.prod_ne_zero_iff.mp hz) j hj
  · intro j _
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb j) _
  · refine ⟨i, mem_univ _, ?_⟩
    rw [pow_mul]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) hi

theorem finite_degree (n : ℕ) : {d : Exp | degree d ≤ n}.Finite := by
  apply (Set.finite_Iic (fun _ : Fin 6 => n)).subset
  intro d hd i
  exact (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hd

theorem mono_uniform {x : Point K} (hx : Small x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : Exp in cofinite, ‖mono x d‖ < ε := by
  let m := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i‖)
  have hb (i : Fin 6) : ‖x i‖ ≤ m :=
    Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_univ i)
  have hpos : 0 ≤ m := (norm_nonneg _).trans (hb 0)
  have hm : m < 1 := by unfold m; rw [Finset.sup'_lt_iff]; exact fun i _ => hx i
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hpos hm).eventually_lt_const he)
  rw [eventually_cofinite]
  apply (finite_degree n).subset
  intro d hd
  change ¬ ‖mono x d‖ < ε at hd
  change degree d ≤ n
  apply le_of_not_gt
  intro h
  apply hd
  refine lt_of_le_of_lt ?_ (hn _ h.le)
  rw [mono_norm, degree, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) _)

variable [IsUltrametricDist K]

/-- The target coefficients are x ∂ₓ L/3. The norm of y/ρ is strictly
less than one. The fixed multiplier need not be integral. -/
def target (w s : K) (n : ℕ) := -2 * w * (Pressure.z (2*n) : K) * s ^ n

theorem target_decay (w : K) {s : K} (hs : ‖s‖ < 1) :
    Tendsto (target w s) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ‖-2*w‖ * ‖s‖^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hs).const_mul ‖-2*w‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze hlim (fun _ => norm_nonneg _) ?_
  intro n
  change ‖target w s n‖ ≤ _
  rw [target, norm_mul, norm_pow, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (norm_nonneg _) (norm_intCast_le_one K _)) (pow_nonneg (norm_nonneg _) _)

def pole (P : Exp → ℕ → K) (d : Exp) (k : ℕ) : K := (k : K) * P d k

/-- Inputs at the level of grouped coefficients. F represents x∂ₓ L/3.
P d k is the coefficient of τ^(-k) in the monomial d of L/3. No summability
or integrality is assumed for the principal coefficients P. -/
structure Projection (x : Point K) (P : Exp → ℕ → K) where
  w : K
  s : K
  strict : ‖s‖ < 1
  F : Exp → K[T;T⁻¹]
  integral : ∀ d n, ‖PowerSeries.coeff n (Decay.expand (F d))‖ ≤ 1
  summed : ∀ n, HasSum (fun d => mono x d * PowerSeries.coeff n (Decay.expand (F d)))
    (target w s n)
  derivative : ∀ d k, (F d).coeff (-(↑(k+1 : ℕ) : ℤ)) = pole P d k - pole P d (k+1)

namespace Projection
variable {x : Point K} {P : Exp → ℕ → K} (h : Projection x P)

theorem integral_coeff (d : Exp) (j : ℤ) : ‖(h.F d).coeff j‖ ≤ 1 := by
  by_contra! hgt
  exact (lt_irrefl _) (Precision.norm_coeff_lt (zero_lt_one.trans hgt)
    (fun n => (h.integral d n).trans_lt hgt) j)

include h in
theorem pole_integral (d : Exp) (k : ℕ) : ‖pole P d k‖ ≤ 1 := by
  induction k with
  | zero => simp [pole]
  | succ k ih =>
    have ha := h.integral_coeff d (-(↑(k+1 : ℕ) : ℤ))
    rw [h.derivative] at ha
    have he := (norm_sub_max _ _).trans (max_le ih ha)
    rwa [sub_sub_cancel] at he

def scaled (d : Exp) : K[T;T⁻¹] := LaurentPolynomial.C (mono x d) * h.F d

omit [IsUltrametricDist K] in
theorem scaled_coeff (d : Exp) (k : ℤ) :
    (h.scaled d).coeff k = mono x d * (h.F d).coeff k := by
  exact AddMonoidAlgebra.coeff_single_zero_mul (h.F d) (mono x d) k

theorem uniform (hx : Small x) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in cofinite, ∀ k : ℤ, ‖(h.scaled d).coeff k‖ < ε := by
  filter_upwards [mono_uniform hx he] with d hd
  intro k
  rw [h.scaled_coeff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.integral_coeff d k)).trans_lt hd

omit [IsUltrametricDist K] in
theorem match_sum (n : ℕ) : HasSum
    (fun d => PowerSeries.coeff n (Decay.expand (h.scaled d))) (target h.w h.s n) := by
  simpa only [scaled, map_mul, Decay.expand, LaurentPolynomial.eval₂_C,
    PowerSeries.coeff_C_mul] using h.summed n

include h in
theorem pole_zero (hx : Small x) (k : ℕ) :
    HasSum (fun d => mono x d * pole P d k) 0 := by
  induction k with
  | zero => simp [pole]
  | succ k ih =>
    have hs := Precision.project_zero (h.uniform hx) h.match_sum (target_decay h.w h.strict)
      (show -(↑(k+1 : ℕ) : ℤ) < 0 by omega)
    simp only [h.scaled_coeff, h.derivative, mul_sub] at hs
    simpa only [sub_sub_cancel, sub_zero] using ih.sub hs

include h in
theorem principal_zero [CharZero K] (hx : Small x) {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun d => mono x d * P d k) 0 := by
  have hs := (h.pole_zero hx k).div_const (k : K)
  have hk' : (k : K) ≠ 0 := by exact_mod_cast hk
  have he (d : Exp) : mono x d * pole P d k / (k : K) = mono x d * P d k := by
    rw [pole, mul_left_comm, mul_div_cancel_left₀ _ hk']
  simpa only [he, zero_div] using hs

end Projection
end Turns.Reversal.Straight
