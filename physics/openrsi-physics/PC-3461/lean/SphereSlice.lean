import SphereAction

/- The orbit interval and the two stabilizers of the actual quotient. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open LensTorus Orbit Global
variable {n : ℕ} [NeZero n] (q : (ZMod n)ˣ)

def arc (x : Segment) := orbit q (cover (x,0))

theorem shift_arc (x : Segment) (t : Torus) :
    wind q t +ᵥ arc q x = orbit q (cover (x,t)) := by
  rw [arc,acts,move,add_zero]

theorem stabilizer (x : Segment) (w : Torus) :
    w +ᵥ arc q x = arc q x ↔ ∃ t : Torus, collapse x t ∧ wind q t = w := by
  constructor
  · obtain ⟨s,rfl⟩ := surj q w
    rw [shift_arc,arc,eq_comm,orbit_eq]
    rintro ⟨d,hd,e⟩
    rw [move,add_zero,eq_comm,collapse_iff] at e
    have ed : wind q d = 0 := by rwa [← kernel] at hd
    exact ⟨s-d,e,by rw [map_sub,ed,sub_zero]⟩
  rintro ⟨t,h,rfl⟩
  rw [shift_arc,arc]
  exact congrArg (orbit q) ((collapse_iff x _ _).mpr (by simpa using h))

theorem all_orbits (y : Horizon q) : ∃ x, ∃ t : Torus, t +ᵥ arc q x = y := by
  obtain ⟨z,rfl⟩ := orbit_surj q y
  obtain ⟨⟨x,t⟩,rfl⟩ := cover_surj z
  exact ⟨x,wind q t,shift_arc q _ _⟩

theorem separate (x y : Segment) (t : Torus) (e : t +ᵥ arc q x = arc q y) : x = y := by
  obtain ⟨s,rfl⟩ := surj q t
  rw [shift_arc,arc,orbit_eq] at e
  obtain ⟨d,_,e⟩ := e
  have eq := congrArg coord e
  rw [coord_rotate,volume,volume] at eq
  exact Subtype.ext eq

theorem primitive_left (x : Segment) (hx : x.val = -1) (t : Torus) :
    t +ᵥ arc q x = arc q x ↔ ∃ u, circle (P q) u = t := by
  rw [stabilizer]
  constructor
  · rintro ⟨⟨u,w⟩,h,rfl⟩
    have ew : w = 0 := h.2 (by linarith)
    exact ⟨u,by rw [ew]; simp [wind,turns,circle]⟩
  rintro ⟨u,rfl⟩
  exact ⟨(u,0),⟨fun e => (e hx).elim,fun _ => rfl⟩,by simp [wind,turns,circle]⟩

theorem primitive_right (x : Segment) (hx : x.val = 1) (t : Torus) :
    t +ᵥ arc q x = arc q x ↔ ∃ u, circle Q u = t := by
  rw [stabilizer]
  constructor
  · rintro ⟨⟨u,w⟩,h,rfl⟩
    have eu : u = 0 := h.1 (by linarith)
    exact ⟨w,by rw [eu]; simp [wind,turns,circle]⟩
  rintro ⟨u,rfl⟩
  exact ⟨(0,u),⟨fun _ => rfl,fun e => (e hx).elim⟩,by simp [wind,turns,circle]⟩

def slice : Slice (P q) Q (Horizon q) where
  prim₁ := (coprime q).1
  prim₂ := (coprime q).2
  path := arc q
  cont := (orbit_cont q).comp (cover_cont.comp (continuous_id.prodMk continuous_const))
  meets := all_orbits q
  separates := separate q
  interior := by
    intro x hx t ht
    obtain ⟨s,h,rfl⟩ := (stabilizer q _ _).mp ht
    have hs : s = 0 := Prod.ext (h.1 hx.1.ne') (h.2 hx.2.ne)
    rw [hs,map_zero]
  left := primitive_left q
  right := primitive_right q
  independent := by rw [determinant]; exact_mod_cast NeZero.ne n

#print axioms stabilizer
#print axioms primitive_left
#print axioms primitive_right
#print axioms slice
end PC3461.Spherical
end
