import DiskLift

/- Match the regular polar expressions to the original spacetime
metric, its restriction to a horizon slice and its one-form. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace PC3461.Disk
open Global AdSGeometry

variable {a : Space} {x : E} {s : ℝ}

theorem square (f : Full a) (hx : x ∈ band) (U S y : ℝ) (p : Plane) :
    let w := tangent U S y p
    a.chart.g x w w = warped a (X x) y p (AdSGeometry.r x) U S := by
  intro w
  have hw : w-hor x w ∈ V := by simp [memV,hor]
  rw [form_split f hx,a.metric.vertical _ _ hw _ hw]
  have e1 : X (w-hor x w) = y := by
    change ξ (w-hor x w) = _
    rw [map_sub,horizontal_zero,sub_zero]
    rfl
  have e2 : α (w-hor x w) = p 0 + AdSGeometry.r x * U := by
    change θ (w-hor x w) = _
    simp [hor,L,show θ w = p 0 from rfl,show θ T = 0 from rfl,show θ M = 0 from rfl,
      show θ e = 1 from rfl,show v w = U from rfl,mul_comm]
  have e3 : β (w-hor x w) = p 1 := by
    change η (w-hor x w) = _
    simp [hor,L,show η w = p 1 from rfl,show η T = 0 from rfl,show η M = 0 from rfl,
      show η e = 0 from rfl]
  rw [e1,e2,e3,show v w = U from rfl,show AdSGeometry.r w = S from rfl]
  simp only [warped,rest,shear,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem horizontal_pair (f : Full a) (hx : x ∈ band) (y : ℝ) (p : Plane) :
    let w := tangent 0 0 y p
    a.chart.g x w w = regular a (X x) y p ∧
      oneForm a.chart x w = normal a (X x) y p := by
  intro w
  have hw : w ∈ V := ⟨rfl,rfl⟩
  constructor
  · simpa [warped,regular,w] using square f hx 0 0 y p
  · rw [oneForm,logPart,angular,a.first _ hw,a.dx hx,a.metric.warp,
      show ξ w = y from rfl,show θ w = p 0 from rfl,show η w = p 1 from rfl]
    unfold normal shear
    ring

/-- The same velocity limit works for the spacetime, the section and
the one-form in every angular branch and at every value of the base. -/
theorem match_lift (f : Full a) (hs : s^2 = 1) {p : Coord} (hp : p ∈ domain)
    (hz : 0 < t p.1) {d : Form} (h : Pulled a s d p.1) (θ φ U R V S : ℝ) (u : Vel) :
    let y := lift a s θ φ U R p
    let v := speed a s V S p.1 u
    let w := speed a s 0 0 p.1 u
    a.chart.g y v v = d.spacetime p.1 u R V S ∧ a.chart.g y w w = d.metric p.1 u ∧
      oneForm a.chart y w = d.one p.1 u := by
  intro y v w
  have hy := band_lift a hs θ φ U R hp hz
  have hy' := horizontal_pair f hy (dx s p.1 u) (axisVel a s p.1 u)
  exact ⟨(square f hy V S (dx s p.1 u) (axisVel a s p.1 u)).trans (h.all u R V S).symm,
    hy'.1.trans (h.eq u).symm,hy'.2.trans (h.one u).symm⟩

#print axioms square
#print axioms horizontal_pair
#print axioms match_lift
end PC3461.Disk
end
