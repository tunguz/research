import PolarAxes

/- Geodesic polar charts before taking the orbit quotient. The
proper-distance ray is (t,0) in a normal disk, and the remaining
coordinate runs along the axis circle. Only the half-turn and the
quarter-turn at the center are used from rotation invariance. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Polar

abbrev Base := ℝ × ℝ
abbrev Tangent := ℝ × ℝ × ℝ
def ex : Tangent := (1,0,0)
def ey : Tangent := (0,1,0)
def ez : Tangent := (0,0,1)
def turn (v : Tangent) : Tangent := (-v.1,-v.2.1,v.2.2)
def quarter (v : Tangent) : Tangent := (-v.2.1,v.1,v.2.2)
def disk (R : ℝ) := {x : Base | x.1^2+x.2^2 < R^2}
def spin (t : ℝ) := t • ey
def lift (M : Mat) (i : Fin 2) (t : ℝ) := M 0 i • spin t + M 1 i • ez

structure Chart (k : Raw) (s : ℝ) where
  R : ℝ
  pos : 0<R
  small : R<k.L
  sign : s^2=1
  M : Mat
  unit : M.det ≠ 0
  g : Base → Tangent →ₗ[ℝ] Tangent →ₗ[ℝ] ℝ
  h : Base → Tangent →ₗ[ℝ] ℝ
  cg : ∀ u v, ContDiffOn ℝ ∞ (fun z => g z u v) (disk R)
  ch : ∀ u, ContDiffOn ℝ ∞ (fun z => h z u) (disk R)
  sym : ∀ z ∈ disk R, ∀ u v, g z u v = g z v u
  positive : ∀ z ∈ disk R, ∀ u : Tangent, u ≠ 0 → 0<g z u u
  half_g : ∀ z ∈ disk R, ∀ u v, g (-z) (turn u) (turn v) = g z u v
  half_h : ∀ z ∈ disk R, ∀ u, h (-z) (turn u) = h z u
  center : ∀ u v, g 0 (quarter u) (quarter v) = g 0 u v
  proper : ∀ t ∈ Ico 0 R, g (t,0) ex ex = 1
  angular : ∀ t ∈ Ico 0 R, ∀ i j, k.H.gram (k.ray s t) i j = g (t,0) (lift M i t) (lift M j t)
  beta : ∀ t ∈ Ico 0 R, ∀ i, k.beta (k.ray s t) i = h (t,0) (lift M i t)
  radial : ∀ t ∈ Ico 0 R, k.radial (k.ray s t) = s*h (t,0) ex

namespace Chart
variable {k : Raw} {s t : ℝ} (c : Chart k s)

def A (t : ℝ) := c.g (t,0) ey ey
def B (t : ℝ) := c.g (t,0) ey ez
def C (t : ℝ) := c.g (t,0) ez ez
def radialForm (t : ℝ) := s*c.h (t,0) ex
def det (t : ℝ) := c.M.det^2*(c.A t*c.C t-c.B t^2)

theorem inside (ht : t ∈ ball c.R) : (t,(0:ℝ)) ∈ disk c.R := by
  change t^2+0^2 < c.R^2
  nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]

theorem cent : (0:ℝ) ∈ Ico 0 c.R := ⟨le_rfl,c.pos⟩

theorem cg' (u v : Tangent) : ContDiffOn ℝ ∞ (fun t => c.g (t,0) u v) (ball c.R) :=
  (c.cg u v).comp (f := fun t => (t,0)) (by fun_prop) (fun _ => c.inside)
theorem ch' (u : Tangent) : ContDiffOn ℝ ∞ (fun t => c.h (t,0) u) (ball c.R) :=
  (c.ch u).comp (f := fun t => (t,0)) (by fun_prop) (fun _ => c.inside)

theorem turn_g (ht : t ∈ ball c.R) (u v : Tangent) :
    c.g (-t,0) (turn u) (turn v) = c.g (t,0) u v := by
  simpa using c.half_g (t,0) (c.inside ht) u v
theorem turn_h (ht : t ∈ ball c.R) (u : Tangent) :
    c.h (-t,0) (turn u) = c.h (t,0) u := by
  simpa using c.half_h (t,0) (c.inside ht) u

@[simp] theorem turn_ex : turn ex = -ex := by simp [turn,ex]
@[simp] theorem turn_ey : turn ey = -ey := by simp [turn,ey]
@[simp] theorem turn_ez : turn ez = ez := by simp [turn,ez]

theorem ea : EvenRay c.R c.A :=
  ⟨c.cg' _ _,fun t ht => by simpa only [turn_ey,map_neg,LinearMap.neg_apply,neg_neg] using! c.turn_g ht ey ey⟩
theorem eb : OddRay c.R c.B := by
  refine ⟨c.cg' _ _,fun t ht => ?_⟩
  apply neg_eq_iff_eq_neg.mp
  simpa only [turn_ey,turn_ez,map_neg,LinearMap.neg_apply] using! c.turn_g ht ey ez
theorem ec : EvenRay c.R c.C :=
  ⟨c.cg' _ _,fun t ht => by simpa only [turn_ez] using! c.turn_g ht ez ez⟩

theorem form_odd : OddRay c.R c.radialForm := by
  refine ⟨contDiffOn_const.mul (c.ch' ex),fun t ht => ?_⟩
  have e : c.h (-t,0) ex = -c.h (t,0) ex := by
    apply neg_eq_iff_eq_neg.mp
    simpa using c.turn_h ht ex
  rw [radialForm,radialForm,e,mul_neg]

theorem at_center : c.A 0 = 1 := by
  have q : quarter ex = ey := by simp [quarter,ex,ey]
  rw [A,← q]
  exact (c.center ex ex).trans (c.proper _ c.cent)

theorem ed : EvenRay c.R c.det := by
  have a := c.ea.smooth
  have b := c.eb.smooth
  have d := c.ec.smooth
  refine ⟨contDiffOn_const.mul ((a.mul d).sub (b.pow 2)),?_⟩
  intro t ht
  rw [det,det,c.ea.parity _ ht,c.ec.parity _ ht,c.eb.parity _ ht,neg_sq]

theorem pc (ht : t ∈ ball c.R) : 0 < c.C t :=
  c.positive _ (c.inside ht) ez (by simp [ez])

theorem pd (ht : t ∈ ball c.R) : 0 < c.det t := by
  have pc' := c.pc ht
  let u := c.C t • ey - c.B t • ez
  have h : u ≠ 0 := by
    intro he
    have e := congrArg (fun w : Tangent => w.2.1) he
    simp [u,ey,ez] at e
    exact pc'.ne' e
  have e : c.g (t,0) u u = c.C t*(c.A t*c.C t-c.B t^2) := by
    simp only [u,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      c.sym _ (c.inside ht) ez ey]
    unfold A B C
    ring
  have m := c.positive _ (c.inside ht) u h
  rw [e] at m
  exact mul_pos (sq_pos_of_ne_zero c.unit) (pos_of_mul_pos_right m pc'.le)

#print axioms ea
#print axioms form_odd
#print axioms at_center
#print axioms ed
#print axioms pd
end Chart
end PC3461.Polar
end
