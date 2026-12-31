import Turns.ReversalSharedUxScaled

/-!
# The shared-eigenvalue chart ux = 1

The first normalization uses only the norm of r, i and b². In particular b
is allowed to vanish until the first comparison proves that it cannot.
The degree-18 row also removes the need to assume that y is integral.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The auxiliary variable y of a P row is b², not the target scale y. -/
def entry (E θ r i : K) : X K := ⟨E, θ, r, (E * θ)^2, i⟩

/-- Initial equations before dividing by b⁴. -/
structure Initial (x : X K) (y : K) : Prop where
  fourth : eval x P4 ≠ 0
  sixth : eval x P6 = (11 : K) * y * eval x P4
  eighth : eval x P8 = (125 : K) * y^2 * eval x P4
  tenth : eval x P10 = (1650 : K) * y^3 * eval x P4
  fourteenth : eval x P14 = (372365 : K) * y^5 * eval x P4
  eighteenth : eval x P18 = (100505204 : K) * y^7 * eval x P4

theorem other_rows {x : X K} {y : K} {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (h₃ : ‖(3:K)‖ < 1) (hw : Good s x wfirst) (h : Initial x y) :
    ‖y * eval x P4‖ < s^2 ∧ ∀ k : ℕ, k < 7 → ∀ n : ℕ, ‖(n:K) * y^(k+1) * eval x P4‖ < s^2 := by
  have h6 := first6 hp hs h₃ hw
  have h11 : ‖(11:K)‖ = 1 := by
    have h' := unit_three h₃ (-4)
    norm_num at h'
    exact h'
  rw [h.sixth,sub_zero,mul_assoc,norm_mul,h11,one_mul] at h6
  refine ⟨h6, ?_⟩
  intro k hk n
  rw [mul_assoc]
  apply small_mul (norm_natCast_le_one _ _)
  rcases le_or_gt ‖y‖ 1 with hy|hy
  · rw [pow_succ,mul_assoc]
    apply small_mul _ h6
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  · have hh := first18 hp hs h₃ hw
    have h18 : ‖(100505204:K)‖ = 1 := by
      have h' := unit_three h₃ (-33501735)
      norm_num at h'
      exact h'
    rw [h.eighteenth,sub_zero,norm_mul,norm_mul,h18,one_mul,norm_pow] at hh
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy.le (by omega : k+1 ≤ 7))
      (norm_nonneg _)).trans_lt hh

theorem initial_scale {x : X K} {y : K}
    (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ ≤ 1) (ht1 : ‖x.t‖ < 1)
    (hr : ‖x.r‖ < 1) (hi : ‖x.i‖ < 1) (hb : ‖x.y‖ < 1)
    (h : Initial x y) :
    ‖x.r‖ < ‖x.y‖ ∧ ‖x.i‖ < ‖x.y‖ ∧ ‖y‖ < 1 := by
  let m := max (max ‖x.r‖ ‖x.i‖) ‖x.y‖
  have mr : ‖x.r‖ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have mi : ‖x.i‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have my : ‖x.y‖ ≤ m := le_max_right _ _
  have h0 : 0 < m := by
    by_contra! h0
    exact h.fourth (zero_P4 x (norm_le_zero_iff.mp (mr.trans h0))
      (norm_le_zero_iff.mp (mi.trans h0)) (norm_le_zero_iff.mp (my.trans h0)))
  have h1 : m < 1 := max_lt (max_lt hr hi) hb
  have hw : Good m x wfirst :=
    ⟨has_le (by rw [norm_mul,pow_one]; exact (mul_le_of_le_one_left (norm_nonneg _) he).trans mi),
     has_le (by simpa using he), has_lt (by simpa using ht1),
     has_le (by simpa using mr),has_le (by simpa using my),has_le (by simpa using mi)⟩
  obtain ⟨h6,hsmall⟩ := other_rows h0 h1 h₃ hw h
  have h8 := first8 h0 h1 h₃ hw
  have h10 := first10 h0 h1 h₃ hw
  have h14 := first14 h0 h1 h₃ hw
  rw [h.eighth] at h8
  rw [h.tenth] at h10
  rw [h.fourteenth] at h14
  have a := sub_lt (hsmall 1 (by decide) 125) h8
  have b := sub_lt (hsmall 2 (by decide) 1650) h10
  have c := sub_lt (hsmall 4 (by decide) 372365) h14
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, sub_sub_cancel] at a b c
  have d := sub_lt a c
  rw [show 2 * x.r ^ 2 + x.e * x.y * x.i + 2 * x.e ^ 2 * x.i ^ 2 -
      (2 * x.r ^ 2 + x.e * x.y * x.i + x.e ^ 2 * x.i ^ 2) = (x.e*x.i)^2 by ring] at d
  have dei : ‖x.e*x.i‖ < m := by
    rw [norm_pow] at d
    exact lt_of_pow_lt_pow_left₀ 2 h0.le d
  have f : ‖x.e * x.y * x.i‖ < m^2 := by
    rw [show x.e * x.y * x.i = (x.e*x.i)*x.y by ring,norm_mul, sq]
    exact (mul_le_mul_of_nonneg_left my (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right dei h0)
  rw [mul_pow] at d
  have gr := sub_lt (sub_lt c d) f
  rw [add_sub_cancel_right, add_sub_cancel_right, two_norm h₃] at gr
  have gi := sub_lt (sub_lt b d) gr
  rw [add_sub_cancel_right, add_sub_cancel_right, two_norm h₃] at gi
  have hm : ‖x.y‖ = m := by
    by_contra! ne
    have rr := lt_of_pow_lt_pow_left₀ 2 h0.le (by rwa [norm_pow] at gr : ‖x.r‖ ^ 2 < m ^ 2)
    have ii := lt_of_pow_lt_pow_left₀ 2 h0.le (by rwa [norm_pow] at gi : ‖x.i‖ ^ 2 < m ^ 2)
    exact lt_irrefl m (max_lt (max_lt rr ii) (lt_of_le_of_ne my ne))
  have h4 := first4 h0 h1 h₃ hw
  have v4 : ‖eval x P4‖ = m^2 := by
    apply same_norm (x:=x.y^2) (by rw [norm_pow,hm])
    rw [norm_sub_rev]
    rw [show eval x P4 - x.y^2 =
      (eval x P4 - (2*x.i^2+x.y^2+x.r^2)) + (2*x.i^2+x.r^2) by ring]
    exact add_lt h4 (add_lt (by rwa [two_norm h₃]) gr)
  rw [hm]
  rw [norm_pow] at gr gi
  rw [norm_mul,v4] at h6
  exact ⟨lt_of_pow_lt_pow_left₀ 2 h0.le gr, lt_of_pow_lt_pow_left₀ 2 h0.le gi,
    (mul_lt_mul_iff_left₀ (pow_pos h0 2)).mp (by rwa [one_mul])⟩

/-- Parameters after centering the mixed trace by 2br and scaling by b². -/
def recenter (E θ r i y : K) : X K :=
  let b := E * θ
  ⟨E, θ, r / b^2, y, i / b^2 - 2 * b * (r / b^2)⟩

structure Match (E θ r i y : K) : Prop where
  initial : Initial (entry E θ r i) y
  recentered : E * θ ≠ 0 → ShortScaled (recenter E θ r i y)

/-- Any pole of y is already impossible by the finite rows. The argument
uses degree 18 before recentering and degrees through 16 afterwards. -/
theorem excluded (h₃ : ‖(3:K)‖ < 1) (E θ r i y : K) (he : ‖E‖ ≤ 1)
    (ht : 0 < ‖θ‖) (ht1 : ‖θ‖ < 1) (hr : ‖r‖ < 1) (hi : ‖i‖ < 1)
    (h : Match E θ r i y)
    (unit_case : ∀ {x : X K}, Small x → ‖x.e‖ = 1 → ShortScaled x → False)
    (nonunit_case : ∀ {x : X K}, Small x → ‖x.e‖ < 1 → ShortScaled x → False) : False := by
  have hb := small_mul he ht1
  have hb' : ‖(E * θ)^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by decide)
  obtain ⟨ar,ai,ay⟩ := initial_scale h₃ he ht1 hr hi hb' h.initial
  change ‖r‖ < ‖(E * θ)^2‖ at ar
  change ‖i‖ < ‖(E * θ)^2‖ at ai
  have hp := (norm_nonneg r).trans_lt ar
  have hne : E * θ ≠ 0 := fun e => by simp [e] at hp
  have hR : ‖r / (E*θ)^2‖ < 1 := by rwa [norm_div, div_lt_one hp]
  have hi' : ‖i / (E*θ)^2‖ < 1 := by rwa [norm_div, div_lt_one hp]
  have hbr : ‖2 * (E*θ) * (r / (E*θ)^2)‖ < 1 :=
    small_mul (by rw [two_norm h₃]; exact hb.le) hR
  have hs : Small (recenter E θ r i y) := ⟨he,ht,ht1,hR,ay,sub_lt hi' hbr⟩
  rcases he.eq_or_lt with he' | he'
  · exact unit_case hs he' (h.recentered hne)
  · exact nonunit_case hs he' (h.recentered hne)

end Turns.Reversal.Shared.Ux
