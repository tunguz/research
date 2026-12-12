import CreatedCharts

/- Polarization of the spacetime square yields actual continuous
bilinear and linear maps in the centered spatial coordinates. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Created
open Global LensTorus PC3461.Action Geodesic
attribute [local instance] iD iD' iM iM'

def inc : T →L[ℝ] AdSGeometry.E := Cone.inc.comp lin.toContinuousLinearMap

def G (Λ : ℝ) (d : Pair.Field) (x : Pair.T) : MetricForm :=
  (-Λ)⁻¹ • LinearMap.toContinuousLinearMap
    { toFun := fun u => (((Ricci.asChart d).g (Cone.inc x) (inc u)).toContinuousLinearMap.comp inc)
      map_add' := by intros; apply ContinuousLinearMap.ext; intro w; simp
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro w; simp }

def B (d : Pair.Field) (x : Pair.T) : Dual :=
  (Pair.warp d x)⁻¹ •
    (((Ricci.asChart d).g (0,1,x) AdSGeometry.T).toContinuousLinearMap.comp inc -
      (fderiv ℝ (Pair.warp d) x).comp lin.toContinuousLinearMap)

variable {Λ s : ℝ} {M : Space} (D : Atlas.Filling M s)
    (fa : Full M) (ha : Twisted M) (hs : s^2=1) {x : Pair.T}

include fa ha hs

theorem polar (Λ : ℝ) (hx : x ∈ Pair.solid) (u w : T) :
    G Λ D.field x u w = (-Λ)⁻¹ *
      ((Pair.metric D.field x (lin (u+w)) - Pair.metric D.field x (lin u) -
        Pair.metric D.field x (lin w))/2) := by
  change (-Λ)⁻¹ * (Ricci.asChart D.field).g (Cone.inc x) (inc u) (inc w)=_
  rw [Ricci.polarized (D.signature fa ha hs hx),←map_add]
  rfl

theorem diagonal (Λ : ℝ) (hx : x ∈ Pair.solid) (u : T) :
    G Λ D.field x u u = (-Λ)⁻¹ * Pair.metric D.field x (lin u) :=
  congrArg ((-Λ)⁻¹ * ·) (Gaussian.square D fa ha hs hx (inc u))

theorem symmetric (Λ : ℝ) (hx : x ∈ Pair.solid) (u w : T) :
    G Λ D.field x u w=G Λ D.field x w u := by
  rw [polar D fa ha hs Λ hx,polar D fa ha hs Λ hx,add_comm u w]
  ring

theorem positive (hl : Λ<0) (hx : x ∈ Pair.solid) (u : T) (ne : u≠0) :
    0<G Λ D.field x u u := by
  rw [diagonal D fa ha hs Λ hx]
  exact mul_pos (inv_pos.mpr (neg_pos.mpr hl))
    (Pair.positive_metric D fa ha hs hx _ (fun e => ne (lin.injective (e.trans (map_zero _).symm))))

theorem covector (hx : x ∈ Pair.solid) (u : T) :
    B D.field x u = Pair.form D.field x (lin u) := by
  have h : ((0,1,x) : AdSGeometry.E) ∈ Atlas.dom := hx
  have m : D.field (0,1,x) (inc u) = Pair.metric D.field x (lin u) := by
    change D.field (0,1,x) (0,0,lin u)=_
    rw [Gaussian.coefficients]
    ring
  change (Pair.warp D.field x)⁻¹ * ((Ricci.asChart D.field).g (0,1,x) AdSGeometry.T (inc u) -
    fderiv ℝ (Pair.warp D.field) x (lin u))=_
  rw [Ricci.polarized (D.signature fa ha hs h),m,Pair.form,Pair.mixed,
    show AdSGeometry.T+inc u=(1,0,lin u) by
      change ((1:ℝ),0,(0:Pair.T))+(0,0,lin u)=_; simp]
  change _ = ((D.field (0,1,x) (1,0,lin u)-D.field (0,1,x) AdSGeometry.T-
      Pair.metric D.field x (lin u))/2-fderiv ℝ (Pair.warp D.field) x (lin u))/Pair.warp D.field x
  simp only [div_eq_inv_mul]

#print axioms polar
#print axioms positive
#print axioms covector
end PC3461.Created
end
