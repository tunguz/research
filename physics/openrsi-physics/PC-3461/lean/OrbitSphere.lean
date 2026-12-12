import OrbitSlice

/- The two complex coordinates collapse precisely the angular
directions described by the abstract orbit stabilizers. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

def cover (z : Cylinder) := toroidal (z.1.val,z.2)

theorem cover_cont : Continuous cover := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have e : Subtype.val ∘ cover = fun z => rotate z.2 (radii z.1.val) := by
    funext z
    change rotate z.2 (initial z.1.val).val = _
    rw [initial_val z.1.property]
  rw [e]
  unfold rotate radii
  fun_prop

theorem cover_surj : Function.Surjective cover :=
  fun z => ⟨(⟨coord z,coord_mem z⟩,bearings z),bearings_right z⟩

theorem volume (x : Segment) (s : Torus) : coord (cover (x,s)) = x.val := by
  obtain ⟨p,rfl⟩ := LensLattice.surjective s
  exact coord_point x.property p

theorem move (x : Segment) (s d : Torus) :
    rotateS d (cover (x,s)) = cover (x,d+s) := Subtype.ext (rotate_add _ _ _).symm

theorem collapse_iff (x : Segment) (s t : Torus) :
    cover (x,s) = cover (x,t) ↔ collapse x (s-t) := by
  have inj := AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  have left : (initial x.val).val.1 ≠ 0 ↔ x.val ≠ -1 := by
    constructor
    · intro nz e
      apply nz
      rw [initial_val x.property,e]
      norm_num [radii]
    intro ne
    have l := x.property.1.lt_of_ne (Ne.symm ne)
    rw [initial_val x.property]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have right : (initial x.val).val.2 ≠ 0 ↔ x.val ≠ 1 := by
    constructor
    · intro nz e
      apply nz
      rw [initial_val x.property,e]
      norm_num [radii]
    intro ne
    have r := x.property.2.lt_of_ne ne
    rw [initial_val x.property]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [collapse,Prod.fst_sub,Prod.snd_sub,sub_eq_zero,← left,← right]
  constructor
  · intro e
    exact ⟨fun l => inj (Circle.coe_injective (mul_right_cancel₀ l
      (congrArg (fun z : S3 => z.val.1) e))),fun r => inj (Circle.coe_injective (mul_right_cancel₀ r
      (congrArg (fun z : S3 => z.val.2) e)))⟩
  rintro ⟨l,r⟩
  apply Subtype.ext
  change rotate s (initial x.val).val = rotate t (initial x.val).val
  apply Prod.ext
  · by_cases e : (initial x.val).val.1=0
    · simp [rotate,e]
    simp [rotate,l e]
  by_cases e : (initial x.val).val.2=0
  · simp [rotate,e]
  simp [rotate,r e]

variable {n : ℕ} [NeZero n] {P Q : Rod} {q : (ZMod n)ˣ}
  {H : Type*} [TopologicalSpace H] [AddAction Torus H]

theorem fibers (h : Slice P Q H) (e : (turns P Q).ker = deck q) (x y : Cylinder) :
    h.sweep x = h.sweep y ↔ orbit q (cover x) = orbit q (cover y) := by
  obtain ⟨x,s⟩ := x
  obtain ⟨y,t⟩ := y
  rw [h.same,e,orbit_eq]
  constructor
  · rintro ⟨rfl,d,hd,c⟩
    exact ⟨d,hd,(move x s d).trans ((collapse_iff x _ _).mpr c)⟩
  rintro ⟨d,hd,a⟩
  have b := congrArg coord a
  rw [coord_rotate,volume,volume] at b
  obtain rfl : x=y := Subtype.ext b
  exact ⟨rfl,d,hd,(collapse_iff x _ _).mp ((move x s d).symm.trans a)⟩

#print axioms collapse_iff
#print axioms fibers
end PC3461.Orbit
end
