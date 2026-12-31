import Turns.ReversalSharedUxWeight

/-!
# The final comparison at unit E in the shared chart

Write (d,z,r,w,i) for the coordinates after recentering and p for 3.
All arguments are inequalities in the given ultrametric field.
The two homogeneous systems have no nonzero point in the associated graded
ring. In the positive chart the key elimination is
p (z³+p³−zp²) − (z−p) pz(z+p) = p⁴. In the negative chart we obtain
p³ = p(p²−zi) − z(−ip). Neither step requires dividing by a coordinate.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def unitWeight : Weight :=
  ⟨⟨10,false⟩,⟨6,false⟩,⟨2,false⟩,⟨3,false⟩,⟨6,false⟩,⟨4,false⟩⟩

omit [IsUltrametricDist K] in
private lemma unit_mul {s : ℝ} (hs : 0 < s) {a b : K} {m n : ℕ}
    (ha : ‖a‖ ≤ s^m) (hb : ‖b‖ < s^n) : ‖a*b‖ < s^(m+n) := by
  rw [norm_mul, pow_add]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hb (pow_pos hs _))

omit [IsUltrametricDist K] in
private lemma unit_small {s : ℝ} (hs : 0 < s) {a : K} {m : ℕ}
    (h₃ : ‖(3:K)‖ < 1) (ha : ‖a‖ ≤ s^m) : ‖(3:K)*a‖ < s^m := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (pow_pos hs _) h₃)

omit [IsUltrametricDist K] in
private lemma unit_root {s : ℝ} (hs : 0 < s) {a : K} {m n : ℕ}
    (ha : ‖a^n‖ < s^(m*n)) : ‖a‖ < s^m := by
  rw [norm_pow, pow_mul] at ha
  exact lt_of_pow_lt_pow_left₀ n (pow_nonneg hs.le _) ha

omit [IsUltrametricDist K] in
private lemma unit_pow {s : ℝ} {a : K} {m : ℕ}
    (ha : ‖a‖ < s^m) (n : ℕ) (hn : n ≠ 0) : ‖a^n‖ < s^(m*n) := by
  rw [norm_pow, pow_mul]
  exact pow_lt_pow_left₀ ha (norm_nonneg _) hn

theorem unit_plus {x : X K} {s : ℝ} (hs : 0 < s) (h₃ : ‖(3:K)‖ < 1)
    (hp : ‖(3:K)‖ ≤ s^2) (hg : Good s x unitWeight)
    (h6 : ‖x.e + x.y‖ < s^6)
    (h8 : ‖x.e + x.t*x.i - x.y‖ < s^6)
    (h10 : ‖x.e + x.i*3 + (3:K)^3 + x.r^2 - x.t*x.i‖ < s^6)
    (h12 : ‖x.i*3 - x.t*3^2‖ < s^6)
    (h14 : ‖x.i + x.t^2‖ < s^4)
    (h16 : ‖x.r^2 + x.t^3 - x.i*3 - x.t*x.i‖ < s^6) :
    ‖x.e‖ < s^6 ∧ ‖x.t‖ < s^2 ∧ ‖x.r‖ < s^3 ∧ ‖x.y‖ < s^6 ∧
    ‖x.i‖ < s^4 ∧ ‖(3:K)‖ < s^2 := by
  have hd : ‖x.e‖ ≤ s^6 := hg.e.le
  have hz : ‖x.t‖ ≤ s^2 := hg.t.le
  have hi : ‖x.i‖ ≤ s^4 := hg.i.le
  have hδ : ‖x.e - x.t*x.i‖ < s^6 := by
    convert sub_lt (unit_small hs h₃ hd) (add_lt h6 h8) using 2
    ring
  have hc : ‖x.i*3 + (3:K)^3 + x.r^2‖ < s^6 := by
    convert sub_lt h10 hδ using 2
    ring
  have hf : ‖x.r^2 + 2*x.t^3 - x.i*3‖ < s^6 := by
    convert add_lt h16 (unit_mul hs hz h14) using 2
    ring
  have h3ip : ‖(3:K)*(x.i*3)‖ < s^6 := by
    apply unit_small hs h₃
    rw [norm_mul, show 6 = 4+2 by decide, pow_add]
    exact mul_le_mul hi hp (norm_nonneg _) (pow_nonneg hs.le _)
  have h3z : ‖(3:K)*x.t^3‖ < s^6 := by
    apply unit_small hs h₃
    rw [norm_pow, show 6 = 2*3 by decide, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 3
  have hh : ‖x.t^3 + (3:K)^3 - x.t*3^2‖ < s^6 := by
    convert add_lt (add_lt (sub_lt (sub_lt hc hf) h3ip) h3z) h12 using 2
    ring
  have hG : ‖3*x.t*(x.t+3)‖ < s^6 := by
    convert sub_lt (unit_mul hs hp h14) h12 using 2
    ring
  have hdiff : ‖x.t - 3‖ ≤ s^2 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hz (by rwa [norm_neg]))
  have hp' : ‖(3:K)‖ < s^2 := by
    apply unit_root (n:=4) hs
    convert sub_lt (unit_mul hs hp hh) (unit_mul hs hdiff hG) using 2
    ring
  have hp3 : ‖(3:K)^3‖ < s^6 := unit_pow hp' 3 (by decide)
  have hz' : ‖x.t‖ < s^2 := by
    apply unit_root (n:=3) hs
    convert add_lt (sub_lt hh hp3) (unit_mul hs hz (unit_pow hp' 2 (by decide))) using 2
    ring
  have hi' : ‖x.i‖ < s^4 := by
    simpa only [add_sub_cancel_right] using sub_lt h14 (unit_pow hz' 2 (by decide))
  have hd' : ‖x.e‖ < s^6 := by
    simpa only [sub_add_cancel] using add_lt hδ (unit_mul hs hz hi')
  have hw' : ‖x.y‖ < s^6 := by
    simpa only [add_sub_cancel_left] using sub_lt h6 hd'
  have hr' : ‖x.r‖ < s^3 := by
    apply unit_root (n:=2) hs
    simpa only [add_sub_cancel_left] using sub_lt hc (add_lt (unit_mul hs hi hp') hp3)
  exact ⟨hd',hz',hr',hw',hi',hp'⟩

theorem unit_minus {x : X K} {s : ℝ} (hs : 0 < s) (h₃ : ‖(3:K)‖ < 1)
    (hp : ‖(3:K)‖ ≤ s^3) (hg : Good s x unitWeight)
    (h6 : ‖x.y - x.e‖ < s^6)
    (h8 : ‖-x.e - x.y - x.t*x.i‖ < s^6)
    (h10 : ‖(3:K)^2 + x.r^2 - x.e - x.t*x.i‖ < s^6)
    (h12 : ‖-x.i*3‖ < s^7)
    (h14 : ‖x.t^2 - x.i‖ < s^4)
    (h16 : ‖x.r^2 - x.t*x.i‖ < s^6) :
    ‖x.e‖ < s^6 ∧ ‖x.t‖ < s^2 ∧ ‖x.r‖ < s^3 ∧ ‖x.y‖ < s^6 ∧
    ‖x.i‖ < s^4 ∧ ‖(3:K)‖ < s^3 := by
  have hd : ‖x.e‖ ≤ s^6 := hg.e.le
  have hz : ‖x.t‖ ≤ s^2 := hg.t.le
  have hδ : ‖x.e - x.t*x.i‖ < s^6 := by
    convert add_lt (unit_small hs h₃ hd) (add_lt h6 h8) using 2
    ring
  have hh : ‖(3:K)^2 - x.t*x.i‖ < s^6 := by
    convert add_lt (sub_lt h10 h16) hδ using 2
    ring
  have hp' : ‖(3:K)‖ < s^3 := by
    apply unit_root (n:=3) hs
    convert sub_lt (unit_mul hs hp hh) (unit_mul (m:=2) (n:=7) hs hz h12) using 2
    ring
  have hzi : ‖x.t*x.i‖ < s^6 := by
    simpa only [sub_sub_cancel] using sub_lt (unit_pow hp' 2 (by decide)) hh
  have hd' : ‖x.e‖ < s^6 := by simpa only [sub_add_cancel] using add_lt hδ hzi
  have hz' : ‖x.t‖ < s^2 := by
    apply unit_root (n:=3) hs
    convert add_lt (unit_mul hs hz h14) hzi using 2
    ring
  have hi' : ‖x.i‖ < s^4 := by
    simpa only [sub_sub_cancel] using sub_lt (unit_pow hz' 2 (by decide)) h14
  have hw' : ‖x.y‖ < s^6 := by simpa only [sub_add_cancel] using add_lt h6 hd'
  have hr' : ‖x.r‖ < s^3 := by
    apply unit_root (n:=2) hs
    simpa only [sub_add_cancel] using add_lt h16 hzi
  exact ⟨hd',hz',hr',hw',hi',hp'⟩

omit [IsUltrametricDist K] in
/-- Choose a common weighted scale using the twelfth root of a real maximum.
The positive norm of the second coordinate ensures the scale is nonzero. -/
theorem unit_scale {x : X K} (n : ℕ) (hn : n = 2 ∨ n = 3) (h₃ : ‖(3:K)‖ < 1)
    (he : ‖x.e‖ < 1) (hp : 0 < ‖x.t‖) (ht : ‖x.t‖ < 1) (hr : ‖x.r‖ < 1)
    (hy : ‖x.y‖ < 1) (hi : ‖x.i‖ < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ‖(3:K)‖ ≤ s^n ∧ Good s x unitWeight ∧
    ¬ (‖x.e‖ < s^6 ∧ ‖x.t‖ < s^2 ∧ ‖x.r‖ < s^3 ∧ ‖x.y‖ < s^6 ∧
      ‖x.i‖ < s^4 ∧ ‖(3:K)‖ < s^n) := by
  obtain ⟨k,hk,hnk⟩ : ∃ k : ℕ, k ≠ 0 ∧ n*k = 12 := by
    rcases hn with rfl|rfl
    · exact ⟨6,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
  let m := max (‖x.e‖^2) (max (‖x.t‖^6) (max (‖x.r‖^4)
    (max (‖x.y‖^2) (max (‖x.i‖^3) (‖(3:K)‖^k)))))
  have mp : 0 < m :=
    (pow_pos hp 6).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have m1 : m < 1 := max_lt (pow_lt_one₀ (norm_nonneg _) he (by decide))
    (max_lt (pow_lt_one₀ (norm_nonneg _) ht (by decide))
    (max_lt (pow_lt_one₀ (norm_nonneg _) hr (by decide))
    (max_lt (pow_lt_one₀ (norm_nonneg _) hy (by decide))
    (max_lt (pow_lt_one₀ (norm_nonneg _) hi (by decide))
      (pow_lt_one₀ (norm_nonneg _) h₃ hk)))))
  obtain ⟨s,hs,hs1,hm⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s^12 = m := by
    have e := Real.rpow_inv_natCast_pow mp.le (by decide : (12:ℕ) ≠ 0)
    exact ⟨_,Real.rpow_pos_of_pos mp _,lt_of_pow_lt_pow_left₀ 12 zero_le_one
      (by rw [e,one_pow]; exact m1),e⟩
  have up {a : ℝ} {d q : ℕ} (hq : q ≠ 0) (hd : d*q = 12)
      (h : a^q ≤ s^12) : a ≤ s^d := by
    apply le_of_pow_le_pow_left₀ hq (pow_nonneg hs.le _)
    rwa [← pow_mul,hd]
  have down {a : ℝ} {d q : ℕ} (ha : 0 ≤ a) (hq : q ≠ 0) (hd : d*q = 12)
      (h : a < s^d) : a^q < s^12 := by
    rw [← hd, pow_mul]
    exact pow_lt_pow_left₀ h ha hq
  have le := hm.ge
  simp only [m,max_le_iff] at le
  obtain ⟨de,dt,dr,dy,di,dp⟩ := le
  have e : ‖x.e‖ ≤ s^6 := up (by decide) (by decide) de
  have t : ‖x.t‖ ≤ s^2 := up (by decide) (by decide) dt
  have r : ‖x.r‖ ≤ s^3 := up (by decide) (by decide) dr
  have y : ‖x.y‖ ≤ s^6 := up (by decide) (by decide) dy
  have i : ‖x.i‖ ≤ s^4 := up (by decide) (by decide) di
  have ei : ‖x.e * x.i‖ ≤ s^10 := by
    rw [norm_mul, show 10 = 6+4 by decide,pow_add]
    exact mul_le_mul e i (norm_nonneg _) (pow_nonneg hs.le _)
  refine ⟨s,hs,hs1,up hk hnk dp,
    ⟨has_le ei,has_le e,has_le t,has_le r,has_le y,has_le i⟩,?_⟩
  rintro ⟨ae,at',ar,ay,ai,ap⟩
  have bad : m < s^12 := by
    simp only [m,max_lt_iff]
    exact ⟨down (norm_nonneg _) (by decide) (by decide) ae,
      down (norm_nonneg _) (by decide) (by decide) at',
      down (norm_nonneg _) (by decide) (by decide) ar,
      down (norm_nonneg _) (by decide) (by decide) ay,
      down (norm_nonneg _) (by decide) (by decide) ai,
      down (norm_nonneg _) hk hnk ap⟩
  exact bad.ne hm.symm

end Turns.Reversal.Shared.Ux
