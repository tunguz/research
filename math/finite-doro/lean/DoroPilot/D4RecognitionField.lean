import DoroPilot.D4DiagramFrame

/-!
# Excluding a nontrivial field component on the graph reflection

One signed root gives an obstruction unless the characteristic is three.
In characteristic three, use the product with the opposite root. The two
matrix tests together force the parameter displacement to vanish.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private abbrev proj (F : Type*) [Field F] := QuotientGroup.mk' (scalarSubgroup F)

private theorem cube_sign (g : elementary F) (h : (proj F g)^3 = 1) (v : Vector F) :
    g.val (g.val (g.val v)) = v ∨ g.val (g.val (g.val v)) = -v := by
  rw [← map_pow] at h
  have hh : g^3 ∈ scalarSubgroup F := (QuotientGroup.eq_one_iff _).mp h
  rw [pow_succ, pow_two] at hh
  exact hh.imp (fun a => a v) (fun a => a v)

private theorem central_shift (o : Bool) (t u : F) :
    (projectivePin .central o t)⁻¹ * projectivePin .central o u =
      projectivePin .central o (u-t) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  unfold projectivePin
  rw [← map_mul]
  apply congrArg
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let i := (pinPair .central o).1
  let j := (pinPair .central o).2
  change step i j u x = step i j t (step i j (u-t) x)
  rw [step_add, add_sub_cancel]

private theorem central_add (o : Bool) (x y : F) :
    projectivePin .central o (x+y) = projectivePin .central o x * projectivePin .central o y := by
  apply (inv_mul_eq_iff_eq_mul).mp
  rw [central_shift, add_sub_cancel_left]

private theorem central_cube (d : F) (h : (projectivePin .central false d)^3 = 1) :
    3 * d = 0 := by
  let v : Vector F := ![0, 0, 1, 0, 0, 0, 0, 0]
  rcases cube_sign (pinRoot .central false d) h v with he | he <;>
    have e := congrFun he 1 <;> simp [v,pinRoot,pinPair,root,stepPerm,step,mate] at e <;>
      linear_combination e

private theorem opposite_cube (d : F)
    (h : (projectivePin .central false d * projectivePin .central true d)^3 = 1) :
    3 * d^2 + d^4 = 0 := by
  let v : Vector F := ![1, 0, 1, 0, 0, 0, 0, 0]
  let g := pinRoot .central false d * pinRoot .central true d
  have hg : (proj F g)^3 = 1 := by rw [show proj F g = _ from map_mul (proj F) _ _]; exact h
  have he : g.val (g.val (g.val v)) = v := by
    rcases cube_sign g hg v with he | he
    · exact he
    · have e := congrFun he 0
      have hm : (1 : F) = -1 := by
        simp [g,v,pinRoot,pinPair,root,stepPerm,step,mate] at e
        exact e
      rw [he]
      funext i
      change -v i = v i
      rw [← neg_one_mul, ← hm, one_mul]
  have e := congrFun he 2
  simp [g,v,pinRoot,pinPair,root,stepPerm,step,mate] at e
  linear_combination e

/-- A field automorphism moving one parameter on the central positive and
negative root groups produces a translation of nontrivial cube in the
standard rotation's fixed group. -/
theorem field_twist_witness (f : MulAut (Projective F)) (t u : F) (hne : t ≠ u)
    (h : ∀ o, f (projectivePin .central o t) = projectivePin .central o u) :
    ∃ x, graphRotation F (x⁻¹ * (graphReflection F * f) x) =
      x⁻¹ * (graphReflection F * f) x ∧ (x⁻¹ * (graphReflection F * f) x)^3 ≠ 1 := by
  let X := projectivePin (F := F) .central false
  let Y := projectivePin (F := F) .central true
  let d := u-t
  have hx : (graphReflection F * f) (X t) = X u := by
    rw [MulAut.mul_apply, h false, graphReflection_pin]; rfl
  have hy : (graphReflection F * f) (Y t) = Y u := by
    rw [MulAut.mul_apply, h true, graphReflection_pin]; rfl
  have rx (z : F) : graphRotation F (X z) = X z := graphRotation_pin .. 
  have ry (z : F) : graphRotation F (Y z) = Y z := graphRotation_pin ..
  by_contra! contra
  have h1 := contra (X t) (by rw [hx, map_mul, map_inv, rx, rx])
  have h2 := contra (X t * Y t) (by
    rw [map_mul (graphReflection F * f), hx, hy]
    simp only [map_mul, map_inv, rx, ry])
  rw [hx] at h1
  rw [map_mul (graphReflection F * f), hx, hy] at h2
  have e1 : 3*d = 0 := central_cube d (by rw [← central_shift]; exact h1)
  have e2 : 3*d^2 + d^4 = 0 := by
    apply opposite_cube
    have e : X d * Y d = MulAut.conj (Y t) ((X t * Y t)⁻¹ * (X u * Y u)) := by
      rw [show X d = _ from (central_shift false t u).symm,
        show Y d = _ from (central_shift true t u).symm, MulAut.conj_apply]
      change ((X t)⁻¹ * X u) * ((Y t)⁻¹ * Y u) = _
      have cy : Y u * (Y t)⁻¹ = (Y t)⁻¹ * Y u := by
        have hcomm : Commute (Y u) (Y t) := by
          change projectivePin .central true u * projectivePin .central true t = _
          rw [← central_add, add_comm, central_add]
        exact hcomm.inv_right.eq
      conv => rhs; rw [mul_assoc (Y t) _ (Y t)⁻¹, mul_assoc _ _ (Y t)⁻¹,
        mul_assoc _ _ (Y t)⁻¹, cy]
      group
    change (X d * Y d)^3 = 1
    rw [e, ← map_pow, h2, map_one]
  have z : d^4 = 0 := by linear_combination e2 - d * e1
  exact (pow_ne_zero 4 (sub_ne_zero.mpr hne.symm)) z

end Doro.D4
