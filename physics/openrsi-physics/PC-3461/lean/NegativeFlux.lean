import NegativeSystem

/- Mean value estimates for the two weighted logarithmic derivatives.
   The boundary values of ordinary derivatives have no regularity assumptions. -/
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeFlux

def flux (Q G : ℝ → ℝ) (x : ℝ) := Q x * (deriv G x / G x)

private theorem cont {Q G : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (cq : ContDiffOn ℝ ∞ Q (Icc a b)) (cg : ContDiffOn ℝ ∞ G (Icc a b))
    (pq : Q a = 0) (pg : ∀ x ∈ Icc a b, 0 < G x) :
    ContinuousOn (flux Q G) (Icc a t) := by
  have cd := (cg.derivWithin (uniqueDiffOn_Icc (ht.1.trans ht.2))
    (m := ∞) (by simp)).continuousOn
  have cf := cq.continuousOn.mul (cd.div cg.continuousOn (fun x hx => (pg x hx).ne'))
  refine (cf.mono (Icc_subset_Icc le_rfl ht.2.le)).congr ?_
  intro x hx
  change Q x * (deriv G x / G x) = Q x * (derivWithin G (Icc a b) x / G x)
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, pq, zero_mul, zero_mul]
  · rw [derivWithin_of_mem_nhds (Icc_mem_nhds h (hx.2.trans_lt ht.2))]

private theorem mvt {F H : ℝ → ℝ} {a t M : ℝ} (ht : a < t)
    (cf : ContinuousOn F (Icc a t)) (fa : F a = 0)
    (df : ∀ x ∈ Ioo a t, HasDerivAt F (H x) x)
    (hm : ∀ x ∈ Ioo a t, |H x| ≤ M) : |F t| ≤ M * (t-a) := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F H ht cf df
  rw [fa, sub_zero] at he
  have hv := ((eq_div_iff (sub_ne_zero.mpr ht.ne')).mp he).symm
  rw [hv, abs_mul, abs_of_pos (sub_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_right (hm x hx) (sub_nonneg.mpr ht.le)

theorem bound {Q G H : ℝ → ℝ} {a b t M : ℝ} (ht : t ∈ Ioo a b)
    (cq : ContDiffOn ℝ ∞ Q (Icc a b)) (cg : ContDiffOn ℝ ∞ G (Icc a b))
    (pq : Q a = 0) (pg : ∀ x ∈ Icc a b, 0 < G x)
    (df : ∀ x ∈ Ioo a b, HasDerivAt (flux Q G) (H x) x)
    (hm : ∀ x ∈ Ioo a t, |H x| ≤ M) : |flux Q G t| ≤ M*(t-a) := by
  exact mvt (F := flux Q G) (H := H) ht.1 (cont ht cq cg pq pg)
    (by simp [flux, pq]) (fun x hx => df x ⟨hx.1, hx.2.trans ht.2⟩) hm

theorem delta {Q G q g H h : ℝ → ℝ} {a b d t M : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a d)
    (cq : ContDiffOn ℝ ∞ Q (Icc a b)) (cg : ContDiffOn ℝ ∞ G (Icc a b))
    (cq' : ContDiffOn ℝ ∞ q (Icc a d)) (cg' : ContDiffOn ℝ ∞ g (Icc a d))
    (pq : Q a = 0) (pq' : q a = 0)
    (pg : ∀ x ∈ Icc a b, 0 < G x) (pg' : ∀ x ∈ Icc a d, 0 < g x)
    (df : ∀ x ∈ Ioo a b, HasDerivAt (flux Q G) (H x) x)
    (df' : ∀ x ∈ Ioo a d, HasDerivAt (flux q g) (h x) x)
    (hm : ∀ x ∈ Ioo a t, |H x - h x| ≤ M) :
    |flux Q G t - flux q g t| ≤ M*(t-a) := by
  exact mvt (F := fun y => flux Q G y - flux q g y) (H := fun y => H y - h y)
    ht.1 ((cont ht cq cg pq pg).sub (cont ht' cq' cg' pq' pg'))
    (by simp [flux, pq, pq']) (fun x hx =>
      (df x ⟨hx.1, hx.2.trans ht.2⟩).fun_sub (df' x ⟨hx.1, hx.2.trans ht'.2⟩)) hm

#print axioms bound
#print axioms delta
end PC3461.NegativeFlux
end
