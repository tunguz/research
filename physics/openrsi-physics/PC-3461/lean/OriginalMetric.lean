import BridgeDisk

/- Gaussian null metric on the whole product of the given smooth horizon with the real null coordinates. The spatial chart can be centered anywhere. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

abbrev Body (H : Type*) := ℝ × ℝ × H

def flatten : Body Action.T ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.re,x.2.2.2.im)
    invFun := fun x => (v x,r x,ξ x,⟨θ x,η x⟩)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := by simp }

def rest : E →L[ℝ] Action.T := (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp flatten.symm.toContinuousLinearMap)

theorem ext {x y : E} (u : v x=v y) (w : r x=r y) (z : rest x=rest y) : x=y :=
  flatten.symm.injective (Prod.ext u (Prod.ext w z))

def domain (A : MetricAtlas H) (p : H) : Set E := {x | rest x ∈ (A.coord p).source}

def project (A : MetricAtlas H) (p : H) (x : E) : Body H := (v x,r x,A.coord p (rest x))

def field (A : MetricAtlas H) (F : H → ℝ) (p : H) (x u : E) :=
  2*v u*r u + A.g p (rest x) (rest u) (rest u) +
    2*r x*v u*A.h p (rest x) (rest u) + r x^2*v u^2*F (A.coord p (rest x))

variable {p : H} {x u : E}

theorem opened (A : MetricAtlas H) (p : H) : IsOpen (domain A p) :=
  (A.coord p).open_source.preimage rest.continuous

theorem chart (A : MetricAtlas H) (p : H) :
    IsLocalHomeomorphOn (project A p) (domain A p) := by
  let R := (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  intro x hx
  exact ⟨flatten.symm.toHomeomorph.toOpenPartialHomeomorph.trans (R.prod (R.prod (A.coord p))),
    ⟨trivial,trivial,trivial,hx⟩,rfl⟩

theorem cover (A : MetricAtlas H) (y : Body H) : ∃ p, y ∈ project A p '' domain A p := by
  obtain ⟨v,r,p⟩ := y
  exact ⟨p,flatten (v,r,0),A.at_zero p,congrArg (fun t => (v,r,t)) (A.point p)⟩

theorem field_cont (c : Continuous F) (hx : x ∈ domain A p) (u : E) :
    ContinuousAt (fun y => field A F p y u) x := by
  have j : ContinuousAt (fun y => A.g p (rest y) (rest u) (rest u)) x :=
    (((A.smooth_g p _ hx).continuousAt.comp rest.continuous.continuousAt).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have l : ContinuousAt (fun y => A.h p (rest y) (rest u)) x :=
    ((A.smooth_h p _ hx).continuousAt.comp rest.continuous.continuousAt).clm_apply
      continuousAt_const
  have h : ContinuousAt (fun y => F (A.coord p (rest y))) x :=
    c.continuousAt.comp ((A.coord p).continuousAt hx |>.comp rest.continuous.continuousAt)
  unfold field
  exact ((continuousAt_const.add j).add ((continuousAt_const.mul r.continuous.continuousAt
    |>.mul continuousAt_const).mul l)).add
    (((r.continuous.continuousAt.pow 2).mul continuousAt_const).mul h)

#print axioms ext
#print axioms chart
#print axioms cover
#print axioms field_cont
end PC3461.Original
end
