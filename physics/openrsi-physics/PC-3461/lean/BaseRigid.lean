import BaseTime

/- The base law determines the Jacobian exactly. The horizontal
identities and the curvature vector then eliminate all angular
drift in either base direction. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

variable {a b : Space} {s : Set E} {f : E → E} {x : E} {c d : ℝ}

theorem differential (h : Rel a b s f) (nz : c ≠ 0)
    (eq : ∀ x ∈ s, v (f x) = c*v x+d ∧ r (f x) = r x/c) (hx : x ∈ s) :
    D f x T = c • T ∧ D f x M = c⁻¹ • M := by
  have dv (u : E) : v (D f x u) = c*v u :=
    (proj v (along (h.df hx) u)).unique
      ((((proj v (ray_d x u)).const_mul c).add_const d).congr_of_eventuallyEq
        ((ray_mem h.dom hx u).mono (fun _ ht => (eq _ ht).1)))
  have dr (u : E) : r (D f x u) = r u/c :=
    (proj r (along (h.df hx) u)).unique
      (((proj r (ray_d x u)).div_const c).congr_of_eventuallyEq
        ((ray_mem h.dom hx u).mono (fun _ ht => (eq _ ht).2)))
  have hj : jac f x = 1 := by simp [jac,dv,dr,nz]
  constructor
  · have e' := h.horizontal hx _ (h.src x hx).l
    rw [hor,dv,dr,vL,rL,mul_one,zero_div,zero_smul,add_zero] at e'
    unfold L at e'
    rw [map_sub,map_smul,h.bracket hx,hj,one_smul,(eq _ hx).2,smul_sub,smul_smul,
      mul_div_cancel₀ _ nz] at e'
    exact sub_left_inj.mp e'
  have m := h.horizontal hx _ (h.src x hx).m
  rw [hor,dv,dr,vM,rM,mul_zero,zero_smul,zero_add,one_div] at m
  exact m

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w}

/-- A global quotient homeomorphism which is locally isometric on the
common regular locus has one affine base action everywhere, and every
chart representative has zero angular drift in the base directions. -/
theorem rigid (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ c d : ℝ, c ≠ 0 ∧
      (∀ y, (φ y).1 = c*y.1+d ∧ (φ y).2.1 = y.2.1/c) ∧
      ∀ s f, PatchIso a b s f → (∀ x ∈ s, projection b w (f x) = φ (projection a q x)) →
        ∀ x ∈ s, D f x T = c • T ∧ D f x M = c⁻¹ • M := by
  obtain ⟨c,d,nz,all⟩ := affine ha hb eq
  refine ⟨c,d,nz,all,?_⟩
  intro s f h rep x hx
  apply differential (d := d) (h.leaf (Real.sqrt_pos.mpr ha.pos).ne' ha.law) nz _ hx
  intro z hz
  have e := all (projection a q z)
  rw [← rep z hz] at e
  exact e

#print axioms differential
#print axioms rigid
end PC3461.Base
end
