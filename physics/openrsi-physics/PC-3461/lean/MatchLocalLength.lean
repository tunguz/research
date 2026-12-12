import MatchLocalData

/- An inward slope bounded below at a small positive Q forces a short
remaining interval. The lower derivative bounds on U and U+V then keep
these two fluxes uniformly small up to the axis. -/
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

theorem tiny : 100*root w x < c := h.small.2.2.2.1

theorem last (ht : t ∈ Ico 0 x) (s : 100*(x-t)≤c) : c*(x-t) ≤ 2*Q w x := by
  have m : Icc t x ⊆ A := Icc_subset_Icc ht.1 le_rfl
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (Q w) (R w) ht.2 (h.cQ.mono m)
    (fun y hy => (h.flow _ ⟨ht.1.trans_lt hy.1,hy.2.le⟩).R)
  have u := h.slope_bound (m (Ioo_subset_Icc_self hz))
  have r : c < R w x := h.small.1
  have j : c ≤ 2*R w z := by linarith [(le_abs_self _).trans u,hz.1,h.coef]
  have k := mul_le_mul_of_nonneg_right j (sub_pos.mpr ht.2).le
  linarith [(eq_div_iff (sub_ne_zero.mpr ht.2.ne')).mp e,h.area ⟨ht.1,ht.2.le⟩]

theorem length : 100*x<c := by
  by_contra! u
  have b := h.last (t:=x-c/100) ⟨by linarith,by linarith [h.coef]⟩ (by linarith)
  have m := sq_lt_sq' (show -c<100*root w x by linarith [h.coef,Real.sqrt_nonneg (Q w x)]) h.tiny
  rw [mul_pow,show root w x ^ 2=Q w x from Real.sq_sqrt
    (h.area (right_mem_Icc.mpr h.time.le))] at m
  nlinarith [sq_nonneg c]

theorem lower (ht : t ∈ A) : c/2 < R w t := by
  have b := (le_abs_self _).trans (h.slope_bound ht)
  have r : c < R w x := h.small.1
  linarith [ht.1,h.length,h.coef]

theorem area_mono : MonotoneOn (Q w) A := by
  apply mono h.cQ
  intro y hy
  exact ⟨_,(h.flow _ ⟨hy.1,hy.2.le⟩).R,le_trans (half_pos h.coef).le
    (h.lower (Ioo_subset_Icc_self hy)).le⟩

theorem length_area : c*x ≤ 2*Q w x := by
  simpa only [sub_zero] using h.last (t:=0) ⟨le_rfl,h.time⟩ (by simpa using h.length.le)

private theorem bound_aux {f : ℝ → ℝ} (hf : ContinuousOn f A)
    (z : f 0=0) (p : 100*|f x|<c)
    (d : ∀ y ∈ B, ∃ u, HasDerivAt f u y ∧ -2 ≤ u) (ht : t ∈ A) :
    20*|f t|<c := by
  have b : MonotoneOn (fun y => f y+2*y) A := by
    apply mono (hf.add (by fun_prop))
    intro y hy
    obtain ⟨u,hu,i⟩ := d y hy
    exact ⟨_,hu.fun_add ((hasDerivAt_id' y).const_mul 2),by linarith⟩
  have l := b (left_mem_Icc.mpr h.time.le) ht ht.1
  have r := b ht (right_mem_Icc.mpr h.time.le) ht.2
  dsimp only at l r
  rw [z] at l
  rw [mul_comm,← lt_div_iff₀ (by norm_num : (0:ℝ)<20),abs_lt]
  constructor <;> linarith [h.coef,h.length,ht.1,ht.2,le_abs_self (f x)]

theorem weakU (ht : t ∈ A) : 20*|U w t|<c := by
  refine h.bound_aux h.cU (by simp [U,h.start,axis]) h.small.2.1 ?_ ht
  intro y hy
  have g := h.pg (Ioo_subset_Icc_self hy)
  have p := h.pp (Ioo_subset_Icc_self hy)
  exact ⟨_,h.dU ⟨hy.1,hy.2.le⟩,by unfold L; linarith [div_pos p g]⟩

theorem weakD (ht : t ∈ A) : 20*|D w t|<c := by
  refine h.bound_aux h.cD (by simp [D,U,V,h.start,axis]) h.small.2.2.1 ?_ ht
  intro y hy
  have g := h.pg (Ioo_subset_Icc_self hy)
  have p := h.pp (Ioo_subset_Icc_self hy)
  exact ⟨_,h.dD ⟨hy.1,hy.2.le⟩,by unfold J; linarith [div_pos h.twist (mul_pos g (sq_pos_of_pos p))]⟩

#print axioms length_area
#print axioms weakU
#print axioms weakD
end Local.Short
end PC3461.Match
end
