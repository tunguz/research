import MatchLocalLength

/- A bound which remains useful arbitrarily close to the singular end.
The two weighted sources are increasing under the preliminary small
flux bounds. No bound on the unknown endpoint values is used. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

namespace Local.Short
variable {a : Data} {w : ℝ → S} {x c t : ℝ}
local notation "A" => Icc (0:ℝ) x
local notation "B" => Ioo (0:ℝ) x
local notation "Jx" => Ioc (0:ℝ) x
variable (h : Short a w x c)
include h

theorem root_pos (ht : t ∈ Jx) : 0 < root w t := Real.sqrt_pos.mpr (h.flow t ht).1.2.2

theorem square (ht : t ∈ A) : root w t ^ 2=Q w t := Real.sq_sqrt (h.area ht)

theorem dG (ht : t ∈ Jx) : HasDerivAt (G w) (G w t*U w t/Q w t) t :=
  d₁ (d₁ (h.flow _ ht).2)

theorem dP (ht : t ∈ Jx) : HasDerivAt (P w) (P w t*V w t/Q w t) t :=
  d₁ (d₂ (d₁ (h.flow _ ht).2))

theorem dL (ht : t ∈ Jx) :
    HasDerivAt (fun s => root w s * L w s)
      (L w t * (R w t/2 + V w t-U w t) / root w t) t := by
  have g := h.pg (Ioc_subset_Icc_self ht)
  have p := h.pp (Ioc_subset_Icc_self ht)
  have r := h.root_pos ht
  have d := (h.dRoot ht).fun_mul ((h.dP ht).fun_div (h.dG ht) g.ne')
  apply d.congr_deriv
  change R w t/(2*root w t)*(P w t / G w t) + root w t * _ = _
  unfold L
  rw [← h.square (Ioc_subset_Icc_self ht)]
  field_simp
  ring

theorem dJ (ht : t ∈ Jx) :
    HasDerivAt (fun s => root w s * J a.2.2.2 w s)
      (J a.2.2.2 w t * (R w t/2 - U w t-2*V w t) / root w t) t := by
  have g := h.pg (Ioc_subset_Icc_self ht)
  have p := h.pp (Ioc_subset_Icc_self ht)
  have r := h.root_pos ht
  have d := (h.dRoot ht).fun_mul ((hasDerivAt_const t a.2.2.2).fun_div
    ((h.dG ht).fun_mul ((h.dP ht).fun_pow 2)) (by positivity))
  apply d.congr_deriv
  change R w t/(2*root w t)*(a.2.2.2 / (G w t*P w t^2)) + root w t * _ = _
  unfold J
  rw [← h.square (Ioc_subset_Icc_self ht)]
  field_simp
  ring

theorem weighted (ht : t ∈ A) :
    100*root w t < c ∧ 100*(root w t * L w t)<c ∧
      100*(root w t * J a.2.2.2 w t)<c := by
  have d (y : ℝ) (hy : y ∈ B) :
      0 < R w y/2 + V w y-U w y ∧ 0 < R w y/2-U w y-2*V w y := by
    have m := Ioo_subset_Icc_self hy
    have u := h.weakU m
    have v := h.weakD m
    unfold D at v
    constructor <;> linarith [h.lower m,le_abs_self (U w y),le_abs_self (U w y+V w y),
      neg_le_abs (U w y),neg_le_abs (U w y+V w y),h.coef]
  have l : MonotoneOn (fun s => root w s*L w s) A := by
    apply mono (h.cRoot.mul (h.cP.div h.cG (fun _ i => (h.pg i).ne')))
    intro y hy
    have n := Ioo_subset_Icc_self hy
    have j : y ∈ Jx := ⟨hy.1,hy.2.le⟩
    exact ⟨_,h.dL j,(div_pos (mul_pos (div_pos (h.pp n) (h.pg n)) (d y hy).1)
      (h.root_pos j)).le⟩
  have b : MonotoneOn (fun s => root w s*J a.2.2.2 w s) A := by
    apply mono (h.cRoot.mul (continuousOn_const.div (h.cG.mul (h.cP.pow 2))
      (fun _ i => mul_ne_zero (h.pg i).ne' (pow_ne_zero _ (h.pp i).ne'))))
    intro y hy
    have n := Ioo_subset_Icc_self hy
    have j : y ∈ Jx := ⟨hy.1,hy.2.le⟩
    have p := div_pos h.twist (mul_pos (h.pg n) (sq_pos_of_pos (h.pp n)))
    exact ⟨_,h.dJ j,(div_pos (mul_pos p (d y hy).2) (h.root_pos j)).le⟩
  have lastPt := right_mem_Icc.mpr h.time.le
  have u : 100*(root w x * L w x)<c := h.small.2.2.2.2.1
  have v : 100*(root w x * J a.2.2.2 w x)<c := h.small.2.2.2.2.2
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (h.area_mono ht lastPt ht.2)) (by norm_num)) h.tiny,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (l ht lastPt ht.2) (by norm_num)) u,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b ht lastPt ht.2) (by norm_num)) v⟩

#print axioms weighted
end Local.Short
end PC3461.Match
end
