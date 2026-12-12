import GlobalAmbient

/- Actual linear transformations in the regular chart. They include the
gauge change in the angles and act on the entire vertical tangent space. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist
variable {a b : Space} {s : Set E} {f : E → E} {x : E} {j u : ℝ}

def push (a b : Space) (j u : ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E =>
        (v x,r x,u*ξ x,j*(θ x + gauge a b u * η x),j*(u * η x))
      map_add' := by intro x y; simp [mul_add]; ring
      map_smul' := by intro c x; simp; exact ⟨by ring, by ring, by ring⟩ }

@[simp] theorem push_v (x : E) : v (push a b j u x) = v x := rfl
@[simp] theorem push_r (x : E) : r (push a b j u x) = r x := rfl
@[simp] theorem push_x (x : E) : ξ (push a b j u x) = u * ξ x := rfl
@[simp] theorem push_X (x : E) : X (push a b j u x) = u * X x := rfl
@[simp] theorem push_θ (x : E) : θ (push a b j u x) =
    j * (θ x + gauge a b u * η x) := rfl
@[simp] theorem push_η (x : E) : η (push a b j u x) = j * (u * η x) := rfl

theorem coords {x y : E} (hv : v x = v y) (hr : r x = r y)
    (hx : ξ x = ξ y) (hθ : θ x = θ y) (hη : η x = η y) : x = y :=
  Prod.ext hv (Prod.ext hr (Prod.ext hx (Prod.ext hθ hη)))

theorem push_left (a b : Space) (js : j^2 = 1) (sg : u^2 = 1) (x : E) :
    push b a j u (push a b j u x) = x := by
  apply coords <;> simp only [push_v,push_r,push_x,push_θ,push_η,gauge]
  all_goals rcases sq_eq_one_iff.mp js with h|h <;>
    rcases sq_eq_one_iff.mp sg with g|g <;> rw [g] <;> try rw [h]
  all_goals ring

theorem push_bij (a b : Space) (js : j^2 = 1) (sg : u^2 = 1) :
    Function.Bijective (push a b j u) :=
  ⟨Function.LeftInverse.injective (push_left a b js sg),
    Function.RightInverse.surjective (push_left b a js sg)⟩

theorem push_mem (a b : Space) (j : ℝ) (sg : u^2 = 1) (hx : x ∈ band) :
    push a b j u x ∈ band := sign_maps sg hx

theorem push_vert (a b : Space) (j u : ℝ) (h : x ∈ V) : push a b j u x ∈ V := h

theorem push_embed (a b : Space) (j : ℝ) (sg : u^2 = 1) (w : Plane) :
    push a b j u (embed w) = j • embed (Angle a b u sg w) := by
  have ax : Angle a b u sg w 0 = w 0 + gauge a b u*w 1 := rfl
  have ay : Angle a b u sg w 1 = u*w 1 := rfl
  apply coords <;> simp [embed,ax,ay,show v e = 0 from rfl,show r e = 0 from rfl,
    show v W = 0 from rfl,show r W = 0 from rfl,show ξ e = 0 from rfl,
    show ξ W = 0 from rfl,show θ e = 1 from rfl,show θ W = 0 from rfl,
    show η e = 0 from rfl,show η W = 1 from rfl] <;> ring

theorem push_radial (a b : Space) (j u : ℝ) :
    push a b j u radial = u • radial := by
  change ((0:ℝ),0,u*1,j*(0+gauge a b u*0),j*(u*0)) = u • radial
  simp [radial]

theorem decompose {w : E} (hw : w ∈ V) :
    w = ξ w • radial + embed ![θ w,η w] := by
  obtain ⟨hv,hr⟩ := memV.mp hw
  apply coords <;> simp [embed,hv,hr,show v e = 0 from rfl,show r e = 0 from rfl,
    show v W = 0 from rfl,show r W = 0 from rfl,show ξ e = 0 from rfl,
    show ξ W = 0 from rfl,show θ e = 1 from rfl,show θ W = 0 from rfl,
    show η e = 0 from rfl,show η W = 1 from rfl,
    show v radial = 0 from rfl,show r radial = 0 from rfl,show ξ radial = 1 from rfl,
    show θ radial = 0 from rfl,show η radial = 0 from rfl]

theorem Angular.vertical (h : Angular a b s f j u) (ha : Twisted a)
    (vary : Varying a) (hx : x ∈ s) {w : E} (hw : w ∈ V) :
    D f x w = push a b j u w := by
  have leaf := h.iso.leaf (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  rw [decompose hw,map_add,map_smul,h.differential x hx,leaf.radial vary hx,
    h.interval _ hx,map_add,map_smul,push_radial,push_embed _ _ _ h.agree.1]

#print axioms push_left
#print axioms push_embed
#print axioms Angular.vertical
end PC3461.Global
end
