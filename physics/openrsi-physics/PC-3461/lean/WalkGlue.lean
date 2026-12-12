import WalkMatch

/- Propagation of local sections along the compact connected orbit interval. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}

def Fits (a : Data H) (d : Line.Model H) (S : Set Segment) :=
  ∃ f, ∀ x ∈ S, Local a d f x

theorem Fits.mono {S U : Set Segment} (i : S ⊆ U) (h : Fits a d U) : Fits a d S := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,fun x hx => h x (i hx)⟩

variable [T2Space H] [ContinuousVAdd Torus H]

theorem attach (s : Fits a d (uIcc x y)) (u : Fits a d (Iic x)) :
    Fits a d (Iic y) := by
  rcases le_or_gt y x with l|l
  · exact u.mono (Iic_subset_Iic.mpr l)
  rw [uIcc_of_le l.le] at s
  rcases x.property.1.eq_or_lt with e|e
  · refine Fits.mono ?_ s
    exact fun z hz => ⟨show x.val ≤ z.val by rw [← e]; exact z.property.1,hz⟩
  have i : x.val ∈ Global.J := ⟨e,lt_of_lt_of_le (show x.val < y.val from l) y.property.2⟩
  obtain ⟨f,h⟩ := u
  obtain ⟨g,b⟩ := s
  have hf := h x self_mem_Iic
  have hg := b x (left_mem_Icc.mpr l.le)
  obtain ⟨t,ht⟩ := (d.quotient.fibers _ _).mp (hg.here.trans hf.here.symm)
  let c := (f x).1-(g x).1
  let k := shift c t g
  have hk : f x=k x := Prod.ext (by simp [k,shift,c]) ht.symm
  have r := identical hf (hg.translate c t) i hk
  let F (z : Segment) := if z≤x then f z else k z
  refine ⟨F,fun z hz => ?_⟩
  rcases lt_trichotomy z x with lo|eq|hi
  · apply (h z lo.le).congr
    filter_upwards [gt_mem_nhds lo] with w hw using ite_eq_left (le_of_lt hw)
  · subst z
    apply hf.congr
    filter_upwards [r] with w hw
    simp [F,hw,k]
  apply ((b z ⟨hi.le,hz⟩).translate c t).congr
  filter_upwards [lt_mem_nhds hi] with w hw using ite_eq_right (not_le.mpr hw)

theorem assemble (pieces : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, Local a d f y) :
    ∃ f, (f left).1=0 ∧ ∀ y, Local a d f y := by
  have : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let R (x y : Segment) := Fits a d (Iic x) → Fits a d (Iic y)
  have loc (x) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨f,k⟩ := pieces x
    filter_upwards [ordConnectedComponent_mem_nhds.mpr k] with y hy
    have line : Fits a d (uIcc x y) := ⟨f,fun _ hz => mem_ordConnectedComponent.mp hy hz⟩
    exact ⟨attach line,attach (by rwa [uIcc_comm])⟩
  have start : Fits a d (Iic left) := by
    obtain ⟨f,k⟩ := pieces left
    refine ⟨f,fun x hx => ?_⟩
    rw [le_antisymm (show x≤left from hx) (show left≤x from x.property.1)]
    exact k.self_of_nhds
  obtain ⟨f,h⟩ := PreconnectedSpace.induction₂' R loc ⟨fun _ _ _ i j => j ∘ i⟩ left right start
  exact ⟨shift (-(f left).1) 0 f,by simp [shift],fun y =>
    (h y y.property.2).translate _ _⟩

#print axioms Fits.mono
#print axioms attach
#print axioms assemble
end PC3461.Walk
end
