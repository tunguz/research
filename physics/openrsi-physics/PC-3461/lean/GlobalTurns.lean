import GlobalAngular

/- The signed angular differential integrates to the action on every
small piece of a torus. Coordinates on its covering plane are turns. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

def turn : Plane →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (2*Real.pi) • embed w
      map_add' := by intros; simp [embed,add_smul]; module
      map_smul' := by intros; simp [embed]; module }

def shift (x : E) (w : Plane) := x + turn w

theorem shift_inj (x : E) : Function.Injective (shift x) := by
  intro z w h
  have e := add_left_cancel h
  have ht := congrArg θ e
  have he := congrArg η e
  have nz : 2*Real.pi ≠ 0 := by positivity
  have eq (z : Plane) : turn z = (2*Real.pi) • (z 0 • AdSGeometry.e + z 1 • W) := rfl
  simp only [eq,map_smul,map_add,smul_eq_mul,show θ AdSGeometry.e = 1 from rfl,
    show θ W = 0 from rfl,show η AdSGeometry.e = 0 from rfl,show η W = 1 from rfl,
    mul_zero,mul_one,add_zero,zero_add] at ht he
  ext i
  fin_cases i
  · exact mul_left_cancel₀ nz ht
  exact mul_left_cancel₀ nz he

@[simp] theorem shift_zero (x : E) : shift x 0 = x := by simp [shift]
@[simp] theorem shift_add (x : E) (w z : Plane) : shift (shift x w) z = shift x (w+z) := by
  simp [shift,add_assoc]

theorem shift_deriv (x : E) (w : Plane) : HasFDerivAt (shift x) turn w :=
  turn.hasFDerivAt.const_add x

@[simp] theorem shift_v (x : E) (w : Plane) : v (shift x w) = v x := by
  have m := (memV.mp (embed_v w)).1
  change v (x+(2*Real.pi) • embed w) = v x
  simp [m]

@[simp] theorem shift_r (x : E) (w : Plane) : r (shift x w) = r x := by
  have m := (memV.mp (embed_v w)).2
  change r (x+(2*Real.pi) • embed w) = r x
  simp [m]

@[simp] theorem shift_x (x : E) (w : Plane) : ξ (shift x w) = ξ x := by
  change ξ (x+(2*Real.pi) • embed w) = ξ x
  simp [embed,show ξ e = 0 from rfl,show ξ W = 0 from rfl]

variable {a b : Space} {s : Set E} {f : E → E} {x : E} {j u : ℝ}

def signed (a b : Space) (j u : ℝ) (sg : u^2 = 1) : Plane →L[ℝ] Plane :=
  j • (Angle a b u sg).toLinearMap.toContinuousLinearMap

theorem signed_apply (sg : u^2 = 1) (w : Plane) :
    signed a b j u sg w = j • Angle a b u sg w := rfl

theorem Angular.shiftEq (h : Angular a b s f j u) {w : Plane} (hx : shift x w ∈ s) :
    ∀ᶠ z in 𝓝 w, f (shift x z) =
      shift (f (shift x w)) (signed a b j u h.agree.1 (z-w)) := by
  let A := signed a b j u h.agree.1
  let L := turn.comp A
  have dh (t : Plane) (ht : shift x t ∈ s) :
      HasFDerivAt (f ∘ shift x) L t := by
    refine ((h.iso.df ht).hasFDerivAt.comp t (shift_deriv x t)).congr_fderiv ?_
    ext z : 1
    symm
    change (2*Real.pi) • embed (j • Angle a b u h.agree.1 z) =
      D f (shift x t) ((2*Real.pi) • embed z)
    rw [map_smul,h.differential _ ht z]
    simp [embed]
    module
  have pre : (shift x) ⁻¹' s ∈ 𝓝 w :=
    (shift_deriv x w).continuousAt (h.iso.dom.mem_nhds hx)
  obtain ⟨ε,hε,inc⟩ := Metric.mem_nhds_iff.mp pre
  have inS (t : Plane) (ht : t ∈ Metric.ball w ε) : shift x t ∈ s := inc ht
  obtain ⟨c,hc⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq
    (convex_ball w ε).isPreconnected
    (fun t ht => (dh t (inS _ ht)).differentiableAt.differentiableWithinAt)
    (g := L) L.differentiable.differentiableOn
    (fun t ht => ((dh t (inS _ ht)).fderiv.trans L.hasFDerivAt.fderiv.symm))
  filter_upwards [Metric.ball_mem_nhds w hε] with z hz
  change (f ∘ shift x) z = (f ∘ shift x) w + L (z-w)
  rw [hc hz,hc (Metric.mem_ball_self hε),map_sub]
  module

#print axioms shift_inj
#print axioms Angular.shiftEq
end PC3461.Global
end
