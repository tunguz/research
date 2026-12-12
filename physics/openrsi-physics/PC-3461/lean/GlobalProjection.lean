import GlobalPoint

/- Projection from the actual angle chart. The rod basis sends turns to
the adapted plane, with a factor 2π for the chart displacement. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

def rods (a : Space) := Lens.basis (Disk.rod a 1) (Disk.rod a (-1))

def phase (a : Space) (x : E) : ℝ × ℝ :=
  let p := Disk.rod a 1
  let q := Disk.rod a (-1)
  let d := 2*Real.pi*LensRods.area p q
  ((θ x*q 1 - η x*q 0)/d,(p 0*η x - p 1*θ x)/d)

def pack (a : Space) (V R t : ℝ) (w : ℝ × ℝ) : E :=
  shift (V,R,t,0,0) (rods a w)

variable {a : Space} {n : ℕ} [NeZero n] {x y : E} {t : ℝ}

def projection (a : Space) (q : (ZMod n)ˣ) (x : E) : Spacetime q :=
  (v x,r x,orbit q (point (X x) (phase a x)))

theorem shift_theta (x : E) (w : Plane) :
    θ (shift x w) = θ x + 2*Real.pi*w 0 := by
  change θ (x+(2*Real.pi) • embed w) = _
  simp [embed,show θ e = 1 from rfl,show θ W = 0 from rfl]

theorem shift_eta (x : E) (w : Plane) :
    η (shift x w) = η x + 2*Real.pi*w 1 := by
  change η (x+(2*Real.pi) • embed w) = _
  simp [embed,show η e = 0 from rfl,show η W = 1 from rfl]

@[simp] theorem pack_v (a : Space) (V R t : ℝ) (w : ℝ × ℝ) : v (pack a V R t w) = V := by
  rw [pack,shift_v]; rfl
@[simp] theorem pack_r (a : Space) (V R t : ℝ) (w : ℝ × ℝ) : r (pack a V R t w) = R := by
  rw [pack,shift_r]; rfl
@[simp] theorem pack_X (a : Space) (V R t : ℝ) (w : ℝ × ℝ) : X (pack a V R t w) = t := by
  rw [pack,shift_X]; rfl

theorem phase_shift (ha : Twisted a) (x : E) (w : ℝ × ℝ) :
    phase a (shift x (rods a w)) = phase a x + w := by
  have d := (Disk.twisting ha).det
  simp only [phase,shift_theta,shift_eta,rods,Lens.basis,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> field_simp [d.ne'] <;> unfold LensRods.area <;> ring

theorem phase_pack (ha : Twisted a) (V R t : ℝ) (w : ℝ × ℝ) : phase a (pack a V R t w) = w := by
  rw [pack,phase_shift ha]
  simp [phase,show θ (V,R,t,0,0) = 0 from rfl,show η (V,R,t,0,0) = 0 from rfl]

theorem pack_phase (ha : Twisted a) (x : E) : pack a (v x) (r x) (X x) (phase a x) = x := by
  have d := (Disk.twisting ha).det
  refine coords (pack_v _ _ _ _ _) (pack_r _ _ _ _ _) (pack_X _ _ _ _ _) ?_ ?_
  all_goals
    simp only [pack,shift_theta,shift_eta,show θ (v x,r x,X x,0,0) = 0 from rfl,
      show η (v x,r x,X x,0,0) = 0 from rfl,zero_add,phase,rods,Lens.basis,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [d.ne']
    unfold LensRods.area
    ring

theorem projection_pack (ha : Twisted a) (q : (ZMod n)ˣ) (V R t : ℝ) (w : ℝ × ℝ) :
    projection a q (pack a V R t w) = (V,R,orbit q (point t w)) := by
  rw [projection,pack_v,pack_r,pack_X,phase_pack ha]

theorem projection_coord (a : Space) (q : (ZMod n)ˣ) (hx : x ∈ band) :
    radialCoord q (projection a q x).2.2 = X x :=
  coord_point (Ioo_subset_Icc_self hx) _

def group (a : Space) (q : (ZMod n)ˣ) := Lens.periodGroup q (Disk.rod a 1) (Disk.rod a (-1))

/-- Equality of regular spacetime images is exactly equivalence by the
full integer period group in the adapted basis. -/
theorem projects (ha : Twisted a) (q : (ZMod n)ˣ) :
    Projects (group a q) (projection a q) := by
  intro x y hx hy
  constructor
  · intro e
    have ex := congrArg (fun z : Spacetime q => radialCoord q z.2.2) e
    rw [projection_coord _ _ hx,projection_coord _ _ hy] at ex
    simp only [projection,Prod.mk.injEq,← ex] at e
    have hl := (orbit_point q hx (phase a x) (phase a y)).mp e.2.2
    refine ⟨_,⟨_,hl,rfl⟩,?_⟩
    change y = shift x (rods a (phase a y - phase a x))
    conv_lhs => rw [← pack_phase ha y]
    conv_rhs => lhs; rw [← pack_phase ha x]
    rw [pack,pack,shift_add,← map_add,add_sub_cancel,e.1,e.2.1,ex]
  rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
  change projection a q x = projection a q (shift x (rods a w))
  rw [projection,projection,shift_v,shift_r,shift_X,phase_shift ha]
  congr 2
  exact (orbit_point q hx _ _).mpr (by rw [add_sub_cancel_left]; exact hw)

#print axioms phase_pack
#print axioms pack_phase
#print axioms projection_pack
#print axioms projects
end PC3461.Global
end
