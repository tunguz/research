import BifurcationBounds

/- Recover both initial derivatives from uniform control of the
function. A fixed difference step bounds the curvature, and arbitrary
smaller difference steps give convergence of derivatives. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal

namespace AxisBounds

variable (u : Root) {a b x : ℝ}

theorem slope_point (p : 0≤a) (l : a<b) (m : b ≤ radius) :
    ∃ y ∈ Ioo a b, |jet 1 u y|≤1/(b-a) := by
  have o := axis_in u (show b ∈ Ioc 0 radius from ⟨p.trans_lt l,m⟩)
  have t : Icc a b ⊆ segment u := Icc_subset_Icc p o.2.le
  obtain ⟨y,i,d⟩ := exists_hasDerivAt_eq_slope (Nodal.warp u) (jet 1 u) l
    ((smooth_g u).continuousOn.mono t) (by
      intro y j
      simpa only [jet,iteratedDerivWithin_zero] using! jet_d u 0
        (show y ∈ Ioo 0 (extent u) from ⟨p.trans_lt j.1,j.2.trans o.2⟩))
  refine ⟨y,i,?_⟩
  rw [d,abs_div,abs_of_pos (sub_pos.mpr l)]
  obtain ⟨k,w⟩ := bounded u (t (left_mem_Icc.mpr l.le))
  obtain ⟨g,r⟩ := bounded u (t (right_mem_Icc.mpr l.le))
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (sub_pos.mpr l).le

theorem curvature_point : ∃ z ∈ Icc 0 radius, |jet 2 u z|≤16777216 := by
  obtain ⟨x,i,l⟩ := slope_point u (a:=0) (b:=1/4096) le_rfl (by norm_num) (by norm_num [radius])
  obtain ⟨y,k,m⟩ := slope_point u (a:=3/4096) (b:=radius) (by norm_num)
    (by norm_num [radius]) le_rfl
  have t : x<y := by linarith [i.2,k.1]
  have r := axis_in u (show y ∈ Ioc 0 radius from ⟨i.1.trans t,k.2.le⟩)
  obtain ⟨z,j,d⟩ := exists_hasDerivAt_eq_slope _ _ t ((jet_smooth u 1).continuousOn.mono
    (Icc_subset_Icc i.1.le r.2.le)) (fun _ h => jet_d u 1 ⟨i.1.trans h.1,h.2.trans r.2⟩)
  refine ⟨z,⟨(i.1.trans j.1).le,(j.2.trans k.2).le⟩,?_⟩
  rw [d,abs_div,abs_of_pos (sub_pos.mpr t),div_le_iff₀ (sub_pos.mpr t)]
  norm_num [radius] at l m
  rw [abs_le]
  constructor <;> linarith [i.2,k.1,(abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp m).1,(abs_le.mp m).2]

theorem variation (c : ContinuousOn (jet 2 u) (Icc 0 radius)) {M : ℝ} (p : 0≤M)
    (v : ∀ y ∈ Ioo 0 radius, |jet 3 u y|≤M) (i : a ∈ Icc 0 radius) (j : b ∈ Icc 0 radius) :
    |jet 2 u b-jet 2 u a|≤M*radius := by
  have l (x y : ℝ) (k : 0≤x) (w : y ≤ radius) (o : x<y) :
      |jet 2 u y-jet 2 u x|≤M*radius := by
    have d := NegativeEstimates.slope_bound (M:=M) o (c.mono (Icc_subset_Icc k w)) (by
      intro r y'
      have s : r ∈ Ioo 0 radius := ⟨k.trans_lt y'.1,y'.2.trans_le w⟩
      exact ⟨_,jet_d u 2 (axis_in u (Ioo_subset_Ioc_self s)),v _ s⟩)
    exact d.trans (mul_le_mul_of_nonneg_left (by linarith) p)
  rcases lt_trichotomy a b with m|rfl|m
  · exact l a b i.1 j.2 m
  · simp only [sub_self,abs_zero]; exact mul_nonneg p radius_pos.le
  rw [abs_sub_comm]
  exact l b a j.1 i.2 m

theorem second_bound (i : x ∈ Icc 0 radius) : |jet 2 u x|≤33554432 := by
  have c := (jet_smooth u 2).continuousOn.mono (show Icc 0 radius ⊆ segment u from
    fun _ j => axis_mem u j)
  obtain ⟨y,k,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr radius_pos.le) c.abs
  have p := abs_nonneg (jet 2 u y)
  obtain ⟨z,l,w⟩ := curvature_point u
  have v := variation u c (show 0≤320*|jet 2 u y| by positivity)
    (fun _ a => third_bound u p (fun _ j => m j) a) l k
  unfold radius at v
  apply le_trans (show |jet 2 u x| ≤ |jet 2 u y| from m i)
  linarith [abs_sub_abs_le_abs_sub (jet 2 u y) (jet 2 u z)]

theorem universal (i : x ∈ Ioo 0 radius) :
    |jet 2 u x|≤33554432 ∧ |jet 3 u x|≤10737418240 :=
  ⟨second_bound u (Ioo_subset_Icc_self i),
    (third_bound u (by norm_num : (0:ℝ)≤33554432) (fun _ k => second_bound u k) i).trans
      (by norm_num)⟩

theorem approximate (n : ℕ) {C : ℝ} (p : 0≤C)
    (h : ∀ y ∈ Ioo 0 radius, |jet (n+2) u y|≤C)
    (i : 0≤a) (l : 0<b) (o : a+b ≤ radius) :
    |jet (n+1) u a-(jet n u (a+b)-jet n u a)/b|≤C*b := by
  have m : Icc a (a+b) ⊆ segment u := fun _ k => axis_mem u ⟨i.trans k.1,k.2.trans o⟩
  have j (x : ℝ) (k : x ∈ Ioo a (a+b)) : x ∈ Ioo 0 radius :=
    ⟨i.trans_lt k.1,k.2.trans_le o⟩
  obtain ⟨x,k,d⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right a l)
    ((jet_smooth u n).continuousOn.mono m)
    (fun _ z => jet_d u n (axis_in u (Ioo_subset_Ioc_self (j _ z))))
  have v := NegativeEstimates.slope_bound (M:=C) k.1 ((jet_smooth u (n+1)).continuousOn.mono
    ((Icc_subset_Icc_right k.2.le).trans m)) (by
      intro y z
      have w := j y ⟨z.1,z.2.trans k.2⟩
      exact ⟨_,jet_d u (n+1) (axis_in u (Ioo_subset_Ioc_self w)),h y w⟩)
  rw [add_sub_cancel_left] at d
  rw [← d,abs_sub_comm]
  exact v.trans (mul_le_mul_of_nonneg_left (by linarith [k.2]) p)

#print axioms universal
#print axioms approximate
end AxisBounds
end PC3461.Bifurcation
end
