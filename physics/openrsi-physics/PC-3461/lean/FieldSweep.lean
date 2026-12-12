import FieldTangent

/- Derivative of an angular translation of a straight ray in a second normal chart. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}
abbrev Domain := Plane × ℝ

def sweep (a : Data H) (p q : H) (n : T) (t : Torus) (x : Domain) :=
  shift a p q (t+LensLattice.reduce x.1) (x.2 • n)

variable {x : Domain} {s z : ℝ} {m : T}

theorem relates (h : x.2 • n ∈ (a.coord p).source)
    (l : (t+LensLattice.reduce x.1) +ᵥ a.coord p (x.2 • n) ∈ (a.coord q).target) :
    Rel a p q (x.2 • n) (sweep a p q n t x) (t+LensLattice.reduce x.1) :=
  ⟨h,(a.coord q).map_target l,((a.coord q).right_inv l).symm⟩

theorem smooth_sweep (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) :
    ContDiffAt ℝ ∞ (sweep a p q n t) x := by
  obtain ⟨r,rfl⟩ := LensLattice.surjective t
  let f (w : Domain) : Plane × T := (r+w.1,w.2 • n)
  have d := a.smooth p q (f x) e.source (by
    simp only [f,map_add]
    exact e.hit)
  convert d.comp (f:=f) x (by unfold f; fun_prop : ContDiffAt ℝ ∞ f x) using 1
  funext y
  simp [sweep,shift,f,Data.coord]

theorem sweep_angle (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) (w : Plane) :
    fderiv ℝ (sweep a p q n t) x (w,0) = V (a.coord q) v w := by
  have b : HasFDerivAt (fun z : Plane => (x.1+z,x.2))
      (ContinuousLinearMap.inl ℝ Plane ℝ) 0 :=
    ((hasFDerivAt_id _).const_add x.1).prodMk (hasFDerivAt_const _ _)
  have f := (smooth_sweep e).differentiableAt (by simp)
  have d : HasFDerivAt (sweep a p q n t) (fderiv ℝ (sweep a p q n t) x)
      (x.1+(0:Plane),x.2) := by rw [add_zero]; exact f.hasFDerivAt
  have l := d.comp (f:=fun z : Plane => (x.1+z,x.2)) 0 b
  have h : sweep a p q n t ∘ (fun z : Plane => (x.1+z,x.2)) =
      fun w : Plane => joint (a.coord q) (w,v) := by
    funext y
    simp only [Function.comp_apply,sweep,joint,move,shift,transition,map_add]
    rw [← add_assoc,add_comm _ (LensLattice.reduce y),add_vadd,e.eq]
  rw [h] at l
  exact DFunLike.congr_fun (l.unique (tangential e.target)) w

theorem sweep_line (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) (y : ℝ) :
    fderiv ℝ (sweep a p q n t) x (0,y) =
      D a p q (t+LensLattice.reduce x.1) (x.2 • n) (y • n) := by
  have b : HasFDerivAt (fun z : ℝ => (x.1,z))
      (ContinuousLinearMap.inr ℝ Plane ℝ) x.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have f := (smooth_sweep e).differentiableAt (by simp)
  have d := f.hasFDerivAt.comp (f:=fun z : ℝ => (x.1,z)) x.2 b
  have g := e.smooth.differentiableAt (by simp)
  have j := g.hasFDerivAt.comp (f:=line n) x.2 ((line n).hasFDerivAt)
  exact DFunLike.congr_fun (d.unique j) y

theorem derivative (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) (y : Domain) :
    fderiv ℝ (sweep a p q n t) x y =
      V (a.coord q) v y.1 + D a p q (t+LensLattice.reduce x.1) (x.2 • n) (y.2 • n) := by
  have eq : (y.1,(0:ℝ))+((0:Plane),y.2) = y := by simp
  exact (congrArg (fderiv ℝ (sweep a p q n t) x) eq.symm).trans (by
    rw [map_add,sweep_angle e,sweep_line e])

#print axioms relates
#print axioms smooth_sweep
#print axioms sweep_angle
#print axioms sweep_line
#print axioms derivative
end PC3461.Field
end
