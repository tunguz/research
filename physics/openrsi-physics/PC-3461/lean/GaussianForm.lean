import RicciScale

/- Recover the horizon data from the completed metric, including the
coefficient of the quadratic time term. The radial coordinate change
is the actual Gaussian null normalization. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Gaussian
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
open Global Atlas Ricci
variable {a : Space} {s : ℝ} {x : E} (d : Filling a s)

def potential (d : Pair.Field) (z : Pair.T) := d (0,1,z) T
def F (d : Pair.Field) (z : Pair.T) := potential d z / (Pair.warp d z)^2

theorem coefficients (V R : ℝ) (z : Pair.T) (L S : ℝ) (u : Pair.T) :
    d.field (V,R,z) (L,S,u) =
      2*Pair.warp d.field z*L*S + Pair.metric d.field z u +
      2*R*L*Pair.mixed d.field z u + R^2*L^2*potential d.field z := by
  have velE (l h : ℝ) (w : Pair.T) : vel (l,h,w) = w := rfl
  have planeE (l h : ℝ) : plane (l,h,z) = Pair.plane z := rfl
  simp only [Pair.warp,Pair.metric,Pair.mixed,potential,T,Filling.field,velE,
    planeE]
  split <;>
    simp [Disk.Form.spacetime,Disk.Form.block,Disk.Form.eta,Disk.j,Disk.norm2,Disk.warped,
      Disk.axisVel,Disk.angle,Disk.rest,Disk.shear,Disk.dx,Disk.r,v,r] <;> ring

theorem norm (V R : ℝ) (z : Pair.T) :
    d.field (V,R,z) T = R^2 * potential d.field z := by
  have h : Pair.metric d.field z 0 = 0 := by
    simp only [Pair.metric,Filling.field]
    split <;>
      simp [Disk.Form.spacetime,Disk.Form.block,Disk.Form.eta,Disk.j,Disk.norm2,Disk.warped,
        Disk.axisVel,Disk.angle,Disk.rest,Disk.shear,Disk.dx,Disk.r,v,r,vel]
  have e : Pair.mixed d.field z 0 = 0 := by rw [Pair.mixed,h]; ring
  change d.field _ (1,0,(0:Pair.T)) = _
  rw [coefficients,e,h]
  ring

def change (d : Pair.Field) (x : E) : E :=
  (v x,r x / Pair.warp d (Cone.tail x),Cone.tail x)

theorem near_coordinate (hx : x ∈ dom) : change d.field x ∈ dom := hx

theorem derivative (ha : Twisted a) (hs : s^2 = 1) (hx : x ∈ dom) (u : E) :
    D (change d.field) x u =
      (v u,(r u * Pair.warp d.field (Cone.tail x) - r x *
        fderiv ℝ (Pair.warp d.field) (Cone.tail x) (Cone.tail u)) /
        (Pair.warp d.field (Cone.tail x))^2,Cone.tail u) := by
  have hg := (Pair.warp_smooth d ha hs (x:=Cone.tail x) hx).differentiableAt (by simp)
  have pg := Pair.warp_pos d hs (x:=Cone.tail x) hx
  have dw : DifferentiableAt ℝ (fun y => Pair.warp d.field (Cone.tail y)) x :=
    hg.comp x Cone.tail.differentiableAt
  have di : DifferentiableAt ℝ (fun y => r y / Pair.warp d.field (Cone.tail y)) x := by
    simp only [div_eq_mul_inv]
    exact r.differentiableAt.mul (dw.inv pg.ne')
  have df : DifferentiableAt ℝ (change d.field) x :=
    v.differentiableAt.prodMk (di.prodMk Cone.tail.differentiableAt)
  have projT := Cone.tail.hasFDerivAt.comp_hasDerivAt 0 (ray_d x u)
  have hw := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 projT (by simp)
  have dr := (proj r (ray_d x u)).fun_div hw (by simpa using pg.ne')
  have e := (proj v (ray_d x u)).prodMk (dr.prodMk projT)
  simp only [ray_zero,Function.comp_apply] at e
  exact (along df u).unique e

theorem normal_form (ha : Twisted a) (hs : s^2 = 1) (hx : x ∈ dom) (u : E) :
    d.field (change d.field x) (D (change d.field) x u) =
      2*v u*r u + Pair.metric d.field (Cone.tail x) (Cone.tail u) +
      2*r x*v u*Pair.form d.field (Cone.tail x) (Cone.tail u) +
      r x^2*v u^2*F d.field (Cone.tail x) := by
  have pg := Pair.warp_pos d hs (x:=Cone.tail x) hx
  rw [derivative d ha hs hx,change,coefficients,Pair.form,F]
  field_simp
  ring

#print axioms coefficients
#print axioms norm
#print axioms normal_form
end PC3461.Gaussian
end
