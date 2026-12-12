import MatchLocalSources

/- Integrate by comparison with the derivative of √Q, whose singularity
at the axis is harmless. This controls the logarithms of both unknown
positive endpoint values. -/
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

theorem zero : root w 0=0 := by simp [root,Q,h.start,axis]

private theorem flux {f : ℝ → ℝ} (cf : ContinuousOn f A) (z : f 0=0)
    (d : ∀ y ∈ B, ∃ v, HasDerivAt f v y ∧ |v| *(2*root w y)≤R w y)
    (ht : t ∈ A) : |f t| ≤ root w t := by
  rw [← sub_zero (f t),← sub_zero (root w t)]
  nth_rw 1 [←z]
  nth_rw 2 [←h.zero]
  refine comparison cf h.cRoot ?_ (left_mem_Icc.mpr h.time.le) ht ht.1
  intro y hy
  have i : y ∈ Jx := ⟨hy.1,hy.2.le⟩
  obtain ⟨u,p,q⟩ := d y hy
  exact ⟨_,_,p,h.dRoot i,(le_div_iff₀ (mul_pos (by norm_num) (h.root_pos i))).mpr q⟩

theorem strongU (ht : t ∈ A) : |U w t| ≤ root w t := by
  refine h.flux h.cU (by simp [U,h.start,axis]) ?_ ht
  intro y hy
  have i : y ∈ Jx := ⟨hy.1,hy.2.le⟩
  have m := Ioo_subset_Icc_self hy
  have r := h.root_pos i
  have g := h.pg m
  have l : 0<L w y := div_pos (h.pp m) g
  obtain ⟨v,u,_⟩ := h.weighted m
  refine ⟨_,h.dU i,?_⟩
  rw [← abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) r),← abs_mul,abs_le]
  constructor <;> linarith [mul_pos r l,mul_pos r g,mul_lt_mul_of_pos_left (h.bound _ i) r,
    h.lower m,h.coef]

theorem strongD (ht : t ∈ A) : |D w t| ≤ root w t := by
  refine h.flux h.cD (by simp [D,U,V,h.start,axis]) ?_ ht
  intro y hy
  have i : y ∈ Jx := ⟨hy.1,hy.2.le⟩
  have m := Ioo_subset_Icc_self hy
  have r := h.root_pos i
  have g := h.pg m
  have j : 0<J a.2.2.2 w y := div_pos h.twist (mul_pos g (sq_pos_of_pos (h.pp m)))
  obtain ⟨v,_,u⟩ := h.weighted m
  refine ⟨_,h.dD i,?_⟩
  rw [← abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) r),← abs_mul,abs_le]
  constructor <;> linarith [mul_pos r j,mul_pos r g,mul_lt_mul_of_pos_left (h.bound _ i) r,
    h.lower m,h.coef]

private theorem log_delta {f : ℝ → ℝ} (cf : ContinuousOn f A)
    (p : ∀ t ∈ A, 0<f t)
    (d : ∀ y ∈ B, ∃ v, HasDerivAt f (f y*v/Q w y) y ∧ |v|≤2*root w y) :
    |Real.log (f x)-Real.log (f 0)| ≤ 8/c*root w x := by
  have j : ContinuousOn (fun y => 8/c*root w y) A := continuousOn_const.mul h.cRoot
  rw [← sub_zero (8/c*root w x)]
  have z : 8/c*root w 0=0 := by rw [h.zero,mul_zero]
  nth_rw 2 [← z]
  refine comparison (cf.log (fun y hy => (p _ hy).ne')) j ?_
    (left_mem_Icc.mpr h.time.le) (right_mem_Icc.mpr h.time.le) h.time.le
  intro y hy
  have i : y ∈ Jx := ⟨hy.1,hy.2.le⟩
  have m := Ioo_subset_Icc_self hy
  have r := h.root_pos i
  have g := p y m
  have b := h.coef
  obtain ⟨u,k,l⟩ := d y hy
  refine ⟨_,_,k.log g.ne',(h.dRoot i).const_mul (8/c),?_⟩
  rw [← h.square m,abs_div,abs_div,abs_mul,abs_of_pos g,abs_of_pos (sq_pos_of_pos r)]
  field_simp
  nlinarith [h.lower m]

theorem deltaG : |Real.log (G w x)-Real.log a.1| ≤ 8/c*root w x := by
  have z : G w 0=a.1 := by simp [G,h.start,axis]
  rw [← z]
  refine h.log_delta h.cG (fun _ => h.pg) ?_
  intro y hy
  have m := h.strongU (Ioo_subset_Icc_self hy)
  exact ⟨_,h.dG ⟨hy.1,hy.2.le⟩,by linarith [abs_nonneg (U w y)]⟩

theorem deltaP : |Real.log (P w x)-Real.log a.2.1| ≤ 8/c*root w x := by
  have z : P w 0=a.2.1 := by simp [P,h.start,axis]
  rw [← z]
  refine h.log_delta h.cP (fun _ => h.pp) ?_
  intro y hy
  have m := h.strongU (Ioo_subset_Icc_self hy)
  have n := h.strongD (Ioo_subset_Icc_self hy)
  refine ⟨_,h.dP ⟨hy.1,hy.2.le⟩,?_⟩
  have b := abs_sub (D w y) (U w y)
  rw [D,add_sub_cancel_left] at b
  exact b.trans (by unfold D at n; linarith)

#print axioms deltaG
#print axioms deltaP
end Local.Short
end PC3461.Match
end
