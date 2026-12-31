import Turns.ReversalStraightWeights
import Mathlib.Tactic.FinCases

/-! # Closing the straight direction from the initial slices -/
noncomputable section
namespace Turns.Reversal.Straight
open Filter Topology IsUltrametricDist Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {x : Point K} {P : Exp → ℕ → K} {k m : ℕ} {t : ℝ}

def initial (x : Point K) (P : Exp → ℕ → K) (stage : Bool) (k m : ℕ) :=
  ∑ d ∈ slice stage m, mono x d * P d k

def Selected (k : ℕ) : Prop := k = 1 ∨ k = 7 ∨ k = 2 ∨ k = 10

theorem Selected.norm {k : ℕ} (h : Selected k) (h₃ : ‖(3 : K)‖ < 1) :
    ‖(k : K)‖ = 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · convert norm_mod_one h₃ 2 using 2; norm_num
  · exact Leading.norm_two h₃
  · convert norm_mod_one h₃ 3 using 2; norm_num

omit [IsUltrametricDist K] in
theorem outside_slice {stage : Bool} {d : Exp} (hx : Small x)
    (ht : 0 < t) (ht' : t < 1) (hb : Bounded x t)
    (hde : stage = true → ‖x 0‖ < t^2 ∧ ‖x 1‖ < t^2)
    (hw : m ≤ weight d) (hd : d ∉ slice stage m) :
    ‖mono x d‖ < t ^ m := by
  rcases hw.eq_or_lt with rfl | h
  · by_cases hρ : d 5 = 0
    · have hs : stage = true := by
        by_contra hg
        exact hd (mem_slice.mpr ⟨rfl,hρ,fun h => (hg h).elim⟩)
      by_cases hD : d 0 = 0
      · have he : d 1 ≠ 0 := fun he =>
          hd (mem_slice.mpr ⟨rfl,hρ,fun _ => ⟨hD,he,hρ⟩⟩)
        exact mono_lt ht hb he (hde hs).2
      · exact mono_lt ht hb hD (hde hs).1
    · exact mono_lt ht hb hρ (by rw [show wt 5 = 0 by decide, pow_zero]; exact hx 5)
  · exact (mono_le hb d).trans_lt (pow_lt_pow_right_of_lt_one₀ ht ht' h)

/-- All discarded monomials, including arbitrarily high powers of ρ, give
a strictly smaller value. No common upper bound for their pole orders is needed. -/
theorem Projection.initial_lt [CharZero K] (h : Projection x P) {stage : Bool}
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x) (hk : Selected k)
    (ht : 0 < t) (ht' : t < 1) (hb : Bounded x t)
    (hde : stage = true → ‖x 0‖ < t^2 ∧ ‖x 1‖ < t^2)
    (hw : ∀ d, P d k ≠ 0 → m ≤ weight d) :
    ‖initial x P stage k m‖ < t ^ m := by
  classical
  have hp : k ≠ 0 := by unfold Selected at hk; omega
  let s := slice stage m
  let f := fun d => mono x d * P d k
  let g := fun d => if d ∈ s then f d else 0
  have hg : HasSum g (initial x P stage k m) := by
    have hg : HasSum g (∑ d ∈ s, g d) := hasSum_sum_of_ne_finset_zero (s := s) (f := g) (fun d hd => ite_eq_right hd)
    have he : (∑ d ∈ s, g d) = initial x P stage k m :=
      sum_congr rfl (fun d hd => ite_eq_left hd)
    rwa [he] at hg
  have hh := hg.sub (h.principal_zero hx hp)
  rw [sub_zero] at hh
  apply Leading.norm_sum_lt (pow_pos ht _) hh
  intro d
  by_cases hd : d ∈ s
  · simpa only [g, f, ite_eq_left hd, sub_self, norm_zero] using pow_pos ht m
  rw [show g d = 0 from ite_eq_right hd, zero_sub, norm_neg]
  by_cases hz : P d k = 0
  · simp only [hz, mul_zero, norm_zero, pow_pos ht]
  have hint := h.pole_integral d k
  rw [pole, norm_mul, hk.norm h₃, one_mul] at hint
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hint).trans_lt
    (outside_slice hx ht ht' hb hde (hw d hz) hd)

structure FourSlices (x : Point K) (P : Exp → ℕ → K) : Prop where
  support : ∀ d k, Selected k → P d k ≠ 0 → Supported d k
  first : initial x P false 1 2 = oneForm 1 (x 0) (x 1)
  seventh : initial x P false 7 8 = oneForm 4 (x 0) (x 1)
  second : initial x P true 2 4 = twoForm 2 (x 2) (x 3)
  tenth : initial x P true 10 12 = twoForm 6 (x 2) (x 3)

theorem strict_all [CharZero K] (h : Projection x P) (g : FourSlices x P)
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x)
    (ht : 0 < t) (ht' : t < 1) (hb : Bounded x t) :
    ‖x 0‖ < t^2 ∧ ‖x 1‖ < t^2 ∧ ‖x 2‖ < t^2 ∧ ‖x 3‖ ^ 2 < t^2 := by
  have odd (k : ℕ) (hk : Selected k) :
      ‖initial x P false k (k+1)‖ < t ^ (k+1) :=
    h.initial_lt h₃ hx hk ht ht' hb (by simp)
      (fun d hd => (g.support d k hk hd).bound)
  have h₁ := odd 1 (by unfold Selected; omega)
  have h₇ := odd 7 (by unfold Selected; omega)
  rw [g.first] at h₁
  rw [g.seventh, show (7+1 : ℕ) = 2 * 4 by decide, pow_mul] at h₇
  have hde := one_strict (D := x 0) (e := x 1) (u := t^2) h₃ (hb 0) (hb 1) h₁ h₇
  have even (k : ℕ) (hk : Selected k) (he : k % 2 = 0) :
      ‖initial x P true k (k+2)‖ < t ^ (k+2) :=
    h.initial_lt h₃ hx hk ht ht' hb (fun _ => hde)
      (fun d hd => (g.support d k hk hd).even_bound he)
  have h₂ := even 2 (by unfold Selected; omega) rfl
  have h₁₀ := even 10 (by unfold Selected; omega) rfl
  rw [g.second, show (2+2 : ℕ) = 2 * 2 by decide, pow_mul] at h₂
  rw [g.tenth, show (10+2 : ℕ) = 2 * 6 by decide, pow_mul] at h₁₀
  have hB : ‖x 3‖ ≤ t := by simpa [wt] using hb 3
  exact ⟨hde.1,hde.2,two_strict h₃ (pow_pos ht 2) (hb 2)
    (pow_le_pow_left₀ (norm_nonneg _) hB 2) h₂ h₁₀⟩

def radius (x : Point K) := max (max ‖x 0‖ ‖x 1‖) (max ‖x 2‖ (‖x 3‖ ^ 2))

/-- The strict bounds contradict the definition of the scale. -/
theorem no_saturated [CharZero K] (h : Projection x P) (g : FourSlices x P)
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x)
    (ht : 0 < t) (ht' : t < 1) (htx : radius x = t ^ 2) (hq : ‖x 4‖ ≤ t) :
    False := by
  have hb : Bounded x t := by
    obtain ⟨he₁, he₂⟩ := max_le_iff.mp htx.le
    obtain ⟨hD, he⟩ := max_le_iff.mp he₁
    obtain ⟨hV, hB⟩ := max_le_iff.mp he₂
    have hB' : ‖x 3‖ ≤ t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht.le hB
    intro i
    fin_cases i <;> simp [wt]
    all_goals first | assumption | exact (hx _).le
  obtain ⟨ha,hb',hc,hd⟩ := strict_all h g h₃ hx ht ht' hb
  exact htx.not_lt (max_lt (max_lt ha hb') (max_lt hc hd))

end Turns.Reversal.Straight
