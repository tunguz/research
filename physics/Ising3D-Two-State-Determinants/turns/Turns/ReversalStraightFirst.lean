import Turns.ReversalStraightEnd
import Mathlib.Analysis.Real.Sqrt

/-! # Two inequalities at the first straight pole

The parameter order here is p, E, ℓ′, B, q, ρ. Three comparisons use the
same uniform estimate for a sum of integral monomials. Neither ramification
nor a strict gap in the value group enters the proof.
-/
noncomputable section
namespace Turns.Reversal.Straight.First
open Finset IsUltrametricDist

def W₀ (i : Fin 6) := if i = 5 then 0 else 1
def W₁ (i : Fin 6) := if i = 3 then 0 else if i = 4 then 1 else 2
def deg (W : Exp) (d : Exp) := ∑ i, W i * d i

theorem deg_0 (d : Exp) : deg W₀ d = d 0 + d 1 + d 2 + d 3 + d 4 := by
  simp [deg, W₀, Fin.sum_univ_succ]; omega

theorem deg_1 (d : Exp) : deg W₁ d = 2 * (d 0 + d 1 + d 2 + d 5) + d 4 := by
  simp [deg, W₁, Fin.sum_univ_succ]; omega

/-- Common exclusions for the remainders A₁+p−2E and A₂+2q². Each term
contains p, E or q. Terms q Bᵇ alone are absent. -/
def Admissible (d : Exp) :=
  0 < d 0 + d 1 + d 4 ∧
  (d 4 = 1 → 0 < d 0 + d 1 + d 2 + d 5)

/-- A₁ has no other terms proportional to p or E alone. -/
def A₁ (d : Exp) :=
  Admissible d ∧ 2 ≤ deg W₀ d + d 5

/-- No term linear in the first five parameters occurs in A₂, at any ρ
order. The pure q² term is removed here. -/
def A₂ (d : Exp) :=
  Admissible d ∧ 2 ≤ deg W₀ d ∧
    (d 4 = 2 → 0 < d 0 + d 1 + d 2 + d 3 + d 5)

variable {K : Type*} [NormedField K] {x : Point K} {t : ℝ}

def Remainder (x : Point K) (A : Exp → Prop) (s : K) : Prop :=
  ∃ c : Exp → K, HasSum (fun d => c d * mono x d) s ∧
    ∀ d, c d ≠ 0 → ‖c d‖ ≤ 1 ∧ A d

structure Estimates (x : Point K) : Prop where
  first : Remainder x A₁ (x 0 - 2 * x 1)
  second : Remainder x A₂ (2 * x 4 ^ 2)

def Bound (x : Point K) (t : ℝ) (W : Exp) := ∀ i, ‖x i‖ ≤ t ^ W i

theorem Remainder.estimate [IsUltrametricDist K] {A : Exp → Prop} {s : K} {W : Exp}
    (h : Remainder x A s) (ht : 0 < t) (ht' : t < 1) (hb : Bound x t W)
    (hw : ∀ d, A d → 2 ≤ deg W d ∧ (deg W d = 2 → ∃ i, d i ≠ 0 ∧ ‖x i‖ < t ^ W i)) :
    ‖s‖ < t^2 := by
  obtain ⟨c,hs,hc⟩ := h
  apply Leading.norm_sum_lt (pow_pos ht _) hs
  intro d
  by_cases hz : c d = 0 ∨ mono x d = 0
  · rw [mul_eq_zero.mpr hz, norm_zero]; exact pow_pos ht _
  obtain ⟨hc',hm⟩ := not_or.mp hz
  obtain ⟨hcoeff,hA⟩ := hc d hc'
  rw [norm_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hcoeff)
  obtain ⟨hle,hw'⟩ := hw d hA
  rw [mono_norm]
  have hb' (i : Fin 6) (_ : i ∈ univ) : ‖x i‖ ^ d i ≤ t ^ (W i * d i) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i) _
  rcases hle.eq_or_lt with he | he
  · obtain ⟨i,hi,hi'⟩ := hw' he.symm
    rw [he, deg, ← prod_pow_eq_pow_sum]
    apply prod_lt_prod₀ _ hb'
    · refine ⟨i,mem_univ _,?_⟩
      rw [pow_mul]
      exact pow_lt_pow_left₀ hi' (norm_nonneg _) hi
    · intro j hj
      rw [← norm_pow]
      exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hm j hj)
  · refine lt_of_le_of_lt ?_ (pow_lt_pow_right_of_lt_one₀ ht ht' he)
    rw [deg, ← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) hb'

def base (x : Point K) := max (max ‖x 0‖ ‖x 1‖) (max ‖x 2‖ ‖x 5‖)
def fast (x : Point K) := max (max ‖x 0‖ ‖x 1‖) (max ‖x 2‖ ‖x 3‖)

theorem bound_one (hx : Small x) (hq : ‖x 4‖ ≤ t) (hb : base x ≤ t^2) :
    Bound x t W₁ := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp hb
  obtain ⟨ha,hb⟩ := max_le_iff.mp hl
  obtain ⟨hc,hd⟩ := max_le_iff.mp hr
  intro i
  fin_cases i <;> simp [W₁]
  all_goals first | assumption | exact (hx _).le

theorem A₂.bound_zero {d : Exp} (hd : A₂ d) (hx : Small x) (hl : fast x < ‖x 4‖) :
    2 ≤ deg W₀ d ∧
      (deg W₀ d = 2 → ∃ i, d i ≠ 0 ∧ ‖x i‖ < ‖x 4‖ ^ W₀ i) := by
  obtain ⟨_,hw,hq⟩ := hd
  refine ⟨hw,?_⟩
  intro he
  rw [deg_0] at he
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hl
  obtain ⟨hp,hE⟩ := max_lt_iff.mp ha
  obtain ⟨hℓ,hB⟩ := max_lt_iff.mp hb
  by_cases h₀ : d 0 = 0
  · by_cases h₁ : d 1 = 0
    · by_cases h₂ : d 2 = 0
      · by_cases h₃ : d 3 = 0
        · exact ⟨5, by omega, by simpa [W₀] using hx 5⟩
        · exact ⟨3,h₃,by simpa [W₀] using hB⟩
      · exact ⟨2,h₂,by simpa [W₀] using hℓ⟩
    · exact ⟨1,h₁,by simpa [W₀] using hE⟩
  · exact ⟨0,h₀,by simpa [W₀] using hp⟩

theorem A₂.bound_one {d : Exp} (hd : A₂ d) (hx : Small x) :
    2 ≤ deg W₁ d ∧
      (deg W₁ d = 2 → ∃ i, d i ≠ 0 ∧ ‖x i‖ < t ^ W₁ i) := by
  obtain ⟨⟨h,hq⟩,hw,hq'⟩ := hd
  rw [deg_1]
  rw [deg_0] at hw
  exact ⟨by omega, fun he => ⟨3,by omega,by simpa [W₁] using hx 3⟩⟩

theorem A₁.bound_one {d : Exp} (hd : A₁ d) (hx : Small x) (hq : ‖x 4‖ < t) :
    2 ≤ deg W₁ d ∧
      (deg W₁ d = 2 → ∃ i, d i ≠ 0 ∧ ‖x i‖ < t ^ W₁ i) := by
  obtain ⟨⟨h,hq'⟩,hw⟩ := hd
  rw [deg_1]
  rw [deg_0] at hw
  refine ⟨by omega, fun he => ?_⟩
  by_cases he' : d 4 = 0
  · exact ⟨3,by omega,by simpa [W₁] using hx 3⟩
  · exact ⟨4,he',by simpa [W₁] using hq⟩

variable [IsUltrametricDist K]

theorem Estimates.fast_bound (h : Estimates x) (h₃ : ‖(3 : K)‖ < 1) (hx : Small x) :
    ‖x 4‖ ≤ fast x := by
  by_contra! hq
  have ht : 0 < ‖x 4‖ := lt_of_le_of_lt
    ((norm_nonneg (x 0)).trans ((le_max_left _ _).trans (le_max_left _ _))) hq
  have hb : Bound x ‖x 4‖ W₀ := by
    obtain ⟨ha,hb⟩ := max_le_iff.mp hq.le
    obtain ⟨hp,hE⟩ := max_le_iff.mp ha
    obtain ⟨hℓ,hB⟩ := max_le_iff.mp hb
    intro i
    fin_cases i <;> simp [W₀]
    all_goals first | assumption | exact (hx _).le
  have he := h.second.estimate ht (hx 4) hb (fun d hd => hd.bound_zero hx hq)
  rw [norm_mul, Leading.norm_two h₃, one_mul, norm_pow] at he
  exact lt_irrefl _ he

theorem Estimates.square (h : Estimates x) (h₃ : ‖(3 : K)‖ < 1) (hx : Small x)
    (hr : x 5 ≠ 0) : ‖x 4‖^2 < base x := by
  by_contra! hq
  have hu : 0 < base x := lt_of_lt_of_le (norm_pos_iff.mpr hr)
    ((le_max_right _ _).trans (le_max_right _ _))
  have ht := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (x 4))
    (by simpa using hu.trans_le hq : (0 : ℝ)^2 < ‖x 4‖^2)
  have he := h.second.estimate ht (hx 4) (bound_one hx le_rfl hq)
    (fun d hd => hd.bound_one hx)
  rw [norm_mul, Leading.norm_two h₃, one_mul, norm_pow] at he
  exact lt_irrefl _ he

theorem Estimates.relation (h : Estimates x) (h₃ : ‖(3 : K)‖ < 1) (hx : Small x)
    (hr : x 5 ≠ 0) : ‖2*x 0 - x 1‖ < base x := by
  let t := Real.sqrt (base x)
  have hu : 0 < base x := lt_of_lt_of_le (norm_pos_iff.mpr hr)
    ((le_max_right _ _).trans (le_max_right _ _))
  have ht : 0 < t := Real.sqrt_pos.mpr hu
  have ht₂ : t ^ 2 = base x := Real.sq_sqrt hu.le
  have ht' : t < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [ht₂, one_pow]
    exact max_lt (max_lt (hx 0) (hx 1)) (max_lt (hx 2) (hx 5))
  have hq : ‖x 4‖ < t :=
    lt_of_pow_lt_pow_left₀ 2 ht.le ((h.square h₃ hx hr).trans_eq ht₂.symm)
  have hs := h.first.estimate ht ht' (bound_one hx hq.le ht₂.ge)
    (fun d hd => hd.bound_one hx hq)
  rw [ht₂] at hs
  rw [show 2*x 0 - x 1 = 2*(x 0 - 2*x 1)+3*x 1 by ring]
  apply add_lt
  · rwa [norm_mul, Leading.norm_two h₃, one_mul]
  · rw [norm_mul]
    have hE : ‖x 1‖ ≤ base x := (le_max_right _ _).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left hu h₃)

end Turns.Reversal.Straight.First
