import IntrinsicSweep

/- Pull back the original metric and one-form through the normal coordinates and angular sweep. Both identities hold before any field equation is imposed. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {d : Line.Model H} {k : Track a d}
    {p q : H} {b s t z : ℝ} {w r : Torus} {n v : T} {x : Domain}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable [ContinuousVAdd Torus H]
variable (e : Field.Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1))
    (u : Horizontal a p ((parameter t z b x).2 • n) n)
    (B : MetricAtlas.Rechart A a)
local notation "f" => localMap a p q n w t z b

omit [ContinuousVAdd Torus H] in
include e B in
theorem change_metric (i j : Idx) :
    (pull (A.g q) (A.h q) (B.φ q ∘ f)).g x i j =
      a.g q v (fderiv ℝ f x (basis i)) (fderiv ℝ f x (basis j)) := by
  have m := e.target
  rw [← projection e] at m
  have r := (B.regular q m).1.differentiableAt (by simp)
  have l := (smooth e).differentiableAt (by simp)
  rw [← projection e,B.metric _ _ m]
  simp only [pull,Function.comp_apply,Matrix.of_apply,fderiv_comp x r l,
    ContinuousLinearMap.comp_apply]

omit [ContinuousVAdd Torus H] in
include e B in
theorem change_form (i : Idx) :
    (pull (A.g q) (A.h q) (B.φ q ∘ f)).h x i =
      a.h q v (fderiv ℝ f x (basis i)) := by
  have m := e.target
  rw [← projection e] at m
  have r := (B.regular q m).1.differentiableAt (by simp)
  have l := (smooth e).differentiableAt (by simp)
  rw [← projection e,B.form _ _ m]
  simp only [pull,Function.comp_apply,fderiv_comp x r l,ContinuousLinearMap.comp_apply]

include e B u in
theorem metric (h : b^2=1)
    (j : ∀ i l, k.raw.H.gram x.2 i l = a.G p ((parameter t z b x).2 • n) i l) (i l : Idx) :
    (pull (A.g q) (A.h q) (B.φ q ∘ f)).g x i l = Distance.metric k.raw x.2 i l := by
  rw [change_metric e B]
  cases i <;> cases l
  · rw [radial e,e.metric,map_smul,map_smul,_root_.smul_apply,u.unit]
    simp [Distance.metric,← sq,h]
  · rw [radial e,angular e,map_smul,map_smul,_root_.smul_apply]
    unfold Field.generator
    rw [Field.perpendicular u e,smul_zero]
    rfl
  · rw [a.sym _ _ e.target,radial e,angular e,map_smul,map_smul,_root_.smul_apply]
    unfold Field.generator
    rw [Field.perpendicular u e,smul_zero]
    rfl
  rename_i i l
  rw [angular e,angular e,Distance.metric,j]
  exact e.gram i l

include e B in
theorem form (j : ∀ i, k.raw.beta x.2 i = a.B p ((parameter t z b x).2 • n) i)
    (r : k.raw.radial x.2 = b*a.h p ((parameter t z b x).2 • n) n) (i : Idx) :
    (pull (A.g q) (A.h q) (B.φ q ∘ f)).h x i = Distance.one k.raw x.2 i := by
  rw [change_form e B]
  cases i
  · rw [radial e,e.covector,map_smul,smul_eq_mul,← r]; rfl
  rename_i i
  rw [angular e]
  exact (e.form i).trans (j i).symm

#print axioms change_metric
#print axioms change_form
#print axioms metric
#print axioms form
end PC3461.Intrinsic
end
