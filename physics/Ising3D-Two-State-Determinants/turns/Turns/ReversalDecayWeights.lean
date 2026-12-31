import Turns.ReversalDecaySector

/-! # Scaling the three parameter degrees η, ℓ and ρ separately -/

noncomputable section
namespace Turns.Projection.Mixed
open Filter Topology

abbrev Degree := ℕ × ℕ × ℕ
def weight {R : Type*} [CommRing R] (η l r : R) (i : Degree) :=
  η^i.1 * l^i.2.1 * r^i.2.2

variable {R K : Type*} [CommRing R] [NormedField K]
    (φ : R →+* K) {η l r : R}

theorem norm_weight (η l r : R) (i : Degree) :
    ‖φ (weight η l r i)‖ = ‖φ η‖^i.1 * ‖φ l‖^i.2.1 * ‖φ r‖^i.2.2 := by
  simp only [weight,map_mul,map_pow,norm_mul,norm_pow]

theorem norm_base (η l r : R) (d : ℕ) :
    ‖φ (weight η l r (d,0,0))‖ = ‖φ η‖ ^ d := by simp [norm_weight]

variable (hη : ‖φ η‖ < 1) (hl : ‖φ l‖ < 1) (hr : ‖φ r‖ < 1)

include hη hl hr

theorem weight_tendsto : Tendsto (φ ∘ weight η l r) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one he hη
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one he hl
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one he hr
  refine eventually_cofinite.mpr ((Set.finite_Iic ((a,b,c) : Degree)).subset ?_)
  rintro ⟨i,j,k⟩ hi
  simp only [Set.mem_ofPred_eq,Function.comp_apply,dist_zero_right,norm_weight, not_lt] at hi
  have ui := pow_le_one₀ (norm_nonneg _) hη.le (n := i)
  have uj := pow_le_one₀ (norm_nonneg _) hl.le (n := j)
  have uk := pow_le_one₀ (norm_nonneg _) hr.le (n := k)
  have h' := hi.trans (mul_le_of_le_one_right (by positivity) uk)
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    exact (not_lt_of_ge (h'.trans (mul_le_of_le_one_right (by positivity) uj)))
      ((pow_le_pow_of_le_one (norm_nonneg _) hη.le hn.le).trans_lt ha)
  · by_contra! hn
    exact (not_lt_of_ge (h'.trans (mul_le_of_le_one_left (by positivity) ui)))
      ((pow_le_pow_of_le_one (norm_nonneg _) hl.le hn.le).trans_lt hb)
  · by_contra! hn
    have hrest := (mul_le_of_le_one_left (by positivity) ui).trans uj
    exact (not_lt_of_ge (hi.trans (mul_le_of_le_one_left (by positivity) hrest)))
      ((pow_le_pow_of_le_one (norm_nonneg _) hr.le hn.le).trans_lt hc)

theorem sole (hη₀ : φ η ≠ 0) {i : Degree} {d : ℕ} (hi : d ≤ i.1)
    (h : ‖φ (weight η l r (d,0,0))‖ ≤ ‖φ (weight η l r i)‖) : i = (d,0,0) := by
  obtain ⟨u,v,w⟩ := i
  rw [norm_base,norm_weight] at h
  dsimp only at hi h
  have hp := norm_pos_iff.mpr hη₀
  have hv := pow_le_one₀ (norm_nonneg _) hl.le (n := v)
  have hw := pow_le_one₀ (norm_nonneg _) hr.le (n := w)
  have h' := h.trans (mul_le_of_le_one_right (by positivity) hw)
  have hu := h'.trans (mul_le_of_le_one_right (by positivity) hv)
  have hud : u = d := le_antisymm (by
    by_contra! hg
    exact (not_lt_of_ge hu) (pow_right_strictAnti₀ hp hη hg)) hi
  subst u
  have hv₀ : v = 0 := by
    by_contra hv'
    have hl' := pow_lt_one₀ (norm_nonneg _) hl hv'
    exact (not_lt_of_ge h') (mul_lt_of_lt_one_right (pow_pos hp _) hl')
  subst v
  rw [pow_zero,mul_one] at h
  have hw₀ : w = 0 := by
    by_contra hw'
    have hr' := pow_lt_one₀ (norm_nonneg _) hr hw'
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_right (pow_pos hp _) hr')
  rw [hw₀]

end Turns.Projection.Mixed
