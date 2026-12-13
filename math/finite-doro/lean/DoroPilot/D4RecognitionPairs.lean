import DoroPilot.D4DiagramFrame

/-!
# The ordered pairs of graph reflections

The fixed-group factorization for the pinned graph supplies transitivity on
ordered pairs of conjugates of two distinguished reflections.
-/

namespace Doro.D4

variable {B : Type*} [Group B]

/-- Fixed elements of a single automorphism. -/
def fixedGroup (a : MulAut B) : Subgroup B :=
  a.toMonoidHom.eqLocus (MonoidHom.id B)

@[simp] theorem mem_fixedGroup {a : MulAut B} {x : B} : x ∈ fixedGroup a ↔ a x = x := Iff.rfl

theorem conj_commute_fixed {a : MulAut B} {x : B} (h : a x = x) :
    a * MulAut.conj x = MulAut.conj x * a := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, h]

theorem conj_through (a : MulAut B) (x : B) :
    a * MulAut.conj x = MulAut.conj (a x) * a := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

/-- A rotation takes the first reflection to the second. -/
theorem rotate_reflection {r s : MulAut B} (T : AutomorphismTriality r s) :
    r * s * r⁻¹ = s * r := by
  have hc : r*r*r = 1 := MulEquiv.ext T.cube
  have hs : s*s = 1 := MulEquiv.ext T.square
  have hd : s*r*(s*r) = 1 := MulEquiv.ext T.dihedral
  have e : s*r*s = r*r := by
    exact mul_right_cancel (b := r) (by rw [hc, mul_assoc _ s, ← hd])
  calc
    _ = s * (s*r*s) * r⁻¹ := by rw [← mul_assoc s (s*r), ← mul_assoc s s, hs]; group
    _ = _ := by rw [e]; group

/-- A standard reflection and a rotation in the right outer coset form a
standard pair up to inner conjugacy, given the fixed-group factorization. -/
theorem align_standard_reflection {R S r s : MulAut B}
    (A : AutomorphismTriality R S) (T : AutomorphismTriality r s)
    (factor : ∀ x : B, ∃ a ∈ fixedGroup S, ∃ b ∈ fixedGroup (S*R), x = a*b)
    (hr : ∃ g, r = MulAut.conj g * R)
    (hs : ∃ c, MulAut.conj c * s * (MulAut.conj c)⁻¹ = S) :
    ∃ d : MulAut B, (d.trans r).trans d.symm = R ∧ (d.trans s).trans d.symm = S := by
  obtain ⟨g, hg⟩ := hr
  obtain ⟨c, he⟩ := hs
  obtain ⟨a, ha, b, hb, hab⟩ := factor (c*g*(R c)⁻¹)
  let C := MulAut.conj c
  let U := MulAut.conj a
  let V := MulAut.conj b
  have hu : S*U = U*S := conj_commute_fixed ha
  have hv : (S*R)*V = V*(S*R) := conj_commute_fixed hb
  have hcr : C*r*C⁻¹ = (U*V)*R := by
    change MulAut.conj c * r * (MulAut.conj c)⁻¹ = MulAut.conj a * MulAut.conj b * R
    rw [hg, ← map_mul, ← hab, map_mul, map_mul, map_inv, ← map_inv MulAut.conj c, mul_assoc,
      mul_assoc, conj_through, map_inv, map_inv]
    group
  change C * s * C⁻¹ = S at he
  have hsec : C * (s*r) * C⁻¹ = U * (S*R) * U⁻¹ := by
    calc
      _ = (C*r*C⁻¹) * (C*s*C⁻¹) * (C*r*C⁻¹)⁻¹ := by rw [← rotate_reflection T]; group
      _ = U * (V * (R*S*R⁻¹) * V⁻¹) * U⁻¹ := by rw [he, hcr]; group
      _ = _ := by rw [rotate_reflection A, ← hv]; group
  have h1 : C*s = U*S*U⁻¹*C := by rw [← hu]; rw [← he]; group
  have h2 : C*r = U*R*U⁻¹*C := by
    apply mul_left_cancel (a := C*s*C⁻¹)
    calc
      _ = C*(s*r)*C⁻¹*C := by group
      _ = _ := by rw [hsec, h1]; group
  refine ⟨C⁻¹ * U, ?_, ?_⟩
  · change (C⁻¹ * U)⁻¹ * r * (C⁻¹ * U) = R
    calc
      _ = U⁻¹ * (C*r) * C⁻¹ * U := by group
      _ = R := by rw [h2]; group
  · change (C⁻¹ * U)⁻¹ * s * (C⁻¹ * U) = S
    calc
      _ = U⁻¹ * (C*s) * C⁻¹ * U := by group
      _ = S := by rw [h1]; group

end Doro.D4
