import FieldData
import LineAction

/- Change of normal chart after an arbitrary torus translation. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}

structure Rel (a : Data H) (p q : H) (u v : T) (t : Torus) : Prop where
  source : u ∈ (a.coord p).source
  target : v ∈ (a.coord q).source
  eq : t +ᵥ a.coord p u = a.coord q v

def shift (a : Data H) (p q : H) (t : Torus) :=
  transition (a.coord p) (a.coord q) t

def D (a : Data H) (p q : H) (t : Torus) (u : T) :=
  fderiv ℝ (shift a p q t) u

namespace Rel
variable (e : Rel a p q u v t)
include e

theorem symm : Rel a q p v u (-t) :=
  ⟨e.target,e.source,by rw [← e.eq,neg_vadd_vadd]⟩
theorem hit : t +ᵥ a.coord p u ∈ (a.coord q).target := by
  rw [e.eq]; exact (a.coord q).map_source e.target
theorem at_point : shift a p q t u = v := by
  rw [shift,transition,e.eq,(a.coord q).left_inv e.target]
theorem smooth : ContDiffAt ℝ ∞ (shift a p q t) u := by
  obtain ⟨w,rfl⟩ := LensLattice.surjective t
  exact (a.smooth p q (w,u) e.source e.hit).comp (f:=fun x : T => (w,x)) u (by fun_prop)
theorem metric (y z : T) :
    a.g q v (D a p q t u y) (D a p q t u z) = a.g p u y z := by
  nth_rw 1 [← e.at_point]
  exact (a.invariant p q t u e.source e.hit).1 _ _
theorem covector (y : T) : a.h q v (D a p q t u y) = a.h p u y := by
  nth_rw 1 [← e.at_point]
  exact (a.invariant p q t u e.source e.hit).2 _
theorem injective : Function.Injective (D a p q t u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  by_contra n
  have i := a.positive p u e.source w n
  rw [← e.metric w w,hw] at i
  simp at i
end Rel

theorem self {u : T} (e : u ∈ (a.coord p).source) : Rel a p p u u 0 :=
  ⟨e,e,zero_vadd _ _⟩

theorem recenter (e : u ∈ (a.coord p).source) : Rel a p (a.coord p u) u 0 0 :=
  ⟨e,(a.action.chart _).at_zero,by rw [zero_vadd]; exact (a.action.chart _).center.symm⟩

theorem tangential (e : u ∈ (a.coord p).source) :
    HasFDerivAt (fun w : Plane => joint (a.coord p) (w,u)) (V (a.coord p) u) 0 := by
  have S : ContDiffAt ℝ ∞ (joint (a.coord p)) (0,u) :=
    a.smooth p p (0,u) e (self e).hit
  exact ((S.comp (f := fun w : Plane => (w,u)) 0 (by fun_prop)).differentiableAt
    (by simp)).hasFDerivAt

#print axioms Rel.symm
#print axioms Rel.at_point
#print axioms Rel.smooth
#print axioms Rel.metric
#print axioms Rel.covector
#print axioms Rel.injective
#print axioms recenter
#print axioms tangential
end PC3461.Field
end
