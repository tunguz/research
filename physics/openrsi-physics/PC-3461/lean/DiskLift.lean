import DiskAngles
import GlobalProjection

/- Lift actual paths in either disk chart to the ordinary angular
coordinates used for the spacetime metric. -/
open Set Filter Topology
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open AdSGeometry Global

def along (p : Coord) (u : Vel) (y : ℝ) : Coord := (path p.1 u y,p.2+y*u.2.2)
def tangent (V R x : ℝ) (w : Plane) : E := (V,R,x,w 0,w 1)
def angles (a : Space) (s θ φ : ℝ) (p : Coord) : Plane :=
  Disk.phase θ p.1 • rod a s + (φ+p.2) • rod a (-s)
def lift (a : Space) (s θ φ V R : ℝ) (p : Coord) : E :=
  tangent V R (Disk.point s (t p.1)) (Disk.angles a s θ φ p)
def speed (a : Space) (s V S : ℝ) (z : Base) (u : Vel) : E :=
  tangent V S (dx s z u) (axisVel a s z u)

variable {a : Space} {s : ℝ} {p : Coord} {n : ℕ} [NeZero n]
theorem lift_eq (a : Space) (hs : s^2 = 1) (θ φ V R : ℝ) (p : Coord) :
    lift a s θ φ V R p = pack a V R (Disk.point s (t p.1))
        (turns s (Disk.phase θ p.1) (φ+p.2)) := by
  have ne : 2*π ≠ 0 := by positivity
  apply coords
  · rw [pack_v]; rfl
  · rw [pack_r]; rfl
  · exact (pack_X _ _ _ _ _).symm
  · rw [pack,shift_theta]
    change Disk.angles _ _ _ _ _ 0 = 0+_
    rcases sq_eq_one_iff.mp hs with h|h <;> subst s <;>
      norm_num [Disk.angles,rods,turns,Lens.basis] <;> field_simp
    ring
  · rw [pack,shift_eta]
    change Disk.angles _ _ _ _ _ 1 = 0+_
    rcases sq_eq_one_iff.mp hs with h|h <;> subst s <;>
      norm_num [Disk.angles,rods,turns,Lens.basis] <;> field_simp
    ring

theorem represented (h : Twisted a) (hs : s^2 = 1) (q : (ZMod n)ˣ)
    (θ φ V R : ℝ) (hp : p ∈ domain) :
    projection a q (lift a s θ φ V R p) = (V,R,orbit q (Disk.embed s φ p)) := by
  rw [lift_eq _ hs,projection_pack h,point_embed hs _ _ hp]

theorem band_lift (a : Space) (hs : s^2 = 1) (θ φ V R : ℝ) (hp : p ∈ domain)
    (hz : 0 < t p.1) : lift a s θ φ V R p ∈ band :=
  maps' hs (show t p.1 ∈ inside from ⟨hz,hp.1⟩)

theorem velocity (a : Space) (s θ φ U R V S : ℝ) (p : Coord) (u : Vel)
    (ht : moved θ p.1 ∈ Complex.slitPlane) :
    HasDerivAt (fun y => lift a s θ φ (U+y*V) (R+y*S) (along p u y))
      (speed a s V S p.1 u) 0 := by
  have d (x y : ℝ) : HasDerivAt (fun b => x+b*y) y 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x)
  have da (i) : HasDerivAt (fun y => Disk.angles a s θ φ (along p u y) i)
      (axisVel a s p.1 u i) 0 := by
    exact ((angular_rate _ u _ ht).mul_const (rod a s i)).fun_add
      (((d p.2 u.2.2).const_add φ).mul_const (rod a (-s) i))
  exact (d U V).prodMk ((d R S).prodMk ((radial_rate p.1 u s).prodMk
    ((da 0).prodMk (da 1))))

#print axioms represented
#print axioms velocity
end PC3461.Disk
end
