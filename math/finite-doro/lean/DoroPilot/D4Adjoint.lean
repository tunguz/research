import DoroPilot.OuterStructure
import DoroPilot.D4RecognitionClasses

/-!
# Adjusting inner-diagonal conjugacy to inner conjugacy

Write Δ for the group of diagonal outer automorphisms. For an involution b
inducing a diagram transposition (possibly times a field automorphism),
every b-fixed element of Δ is a norm y b(y). A torus lift of y therefore
produces an actual lift centralizing b. This proves the inner-conjugacy
statement needed in a fixed inner coset from the adjoint conjugacy theorem.
-/

namespace Doro.D4.OuterData

variable {F : Type} [Field F] {Φ : Subgroup (MulAut (Projective F))} (D : OuterData F Φ)

/-- The outer diagonal group, either trivial or Klein four. -/
def diagonal : Subgroup D.Out := D.diagram.ker ⊓ D.fieldMap.ker

/-- The full inner-diagonal group. -/
def inndiag : Subgroup (MulAut (Projective F)) := D.diagonal.comap D.π

theorem diagonal_comm {v w : D.Out} (hv : v ∈ D.diagonal) (hw : w ∈ D.diagonal) :
    Commute v w := by
  have sq (x : D.Out) (hx : x ∈ D.diagonal) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (D.diagonal_sq x hx.1 hx.2)
  exact ((sq _ (D.diagonal.mul_mem hv hw)).symm.trans (by rw [mul_inv_rev, sq _ hv, sq _ hw]))

private theorem diag_conjugate (a : D.Out) {v : D.Out} (hv : v ∈ D.diagonal) :
    a*v*a⁻¹ ∈ D.diagonal := by
  have hd : D.diagram v = 1 := hv.1
  have hf : D.fieldMap v = 1 := hv.2
  exact ⟨by simp [hd], by simp [hf]⟩

/-- A fixed point of the transposition on the diagonal group is the norm of
its image under the three-cycle. This includes the case of a trivial kernel. -/
theorem diagonal_norm {b v : D.Out} (hv : v ∈ D.diagonal) (hc : Commute b v)
    (hi : b * D.π (graphRotation F) * b⁻¹ = (D.π (graphRotation F))⁻¹) :
    ∃ y ∈ D.diagonal, y * (b*y*b⁻¹) = v := by
  let a := D.π (graphRotation F)
  have ca : a*a*a = 1 := by
    have hh : graphRotation F * graphRotation F * graphRotation F = 1 := (graphFrame F).ρ_cube
    simpa only [map_mul, map_one] using congrArg D.π hh
  have da : D.diagram a = s3PermFrame.ρ := D.graph_section s3PermFrame.ρ
  have fa : D.fieldMap a = 1 := D.graph_field s3PermFrame.ρ
  have dv : D.diagram v = 1 := hv.1
  have fv : D.fieldMap v = 1 := hv.2
  have hn : (v*a)^3 ∈ D.diagonal := by
    refine ⟨?_, ?_⟩
    · change D.diagram ((v*a)^3) = 1
      rw [map_pow, map_mul, dv, one_mul, da]
      decide
    · simp [fv, fa]
  have comm : Commute ((v*a)^3) a := by
    have h := (Commute.refl (v*a)).pow_left 3
    exact mul_left_cancel (a := v) (by
      rw [← mul_assoc, ← (D.diagonal_comm hn hv).eq, mul_assoc, h.eq, mul_assoc])
  have norm : (v*a)^3 = 1 := D.diagonal_fixed _ hn.1 hn.2 comm
  have hfix : b*v*b⁻¹ = v := by rw [hc.eq]; group
  have he : b*(a*v*a⁻¹)*b⁻¹ = a⁻¹*v*a := by
    calc
      _ = (b*a*b⁻¹)*(b*v*b⁻¹)*(b*a*b⁻¹)⁻¹ := by group
      _ = _ := by rw [show b*a*b⁻¹ = a⁻¹ from hi, hfix, inv_inv]
  refine ⟨a*v*a⁻¹, D.diag_conjugate a hv, ?_⟩
  have ha : a⁻¹*a⁻¹ = a := by rw [← mul_inv_rev, eq_inv_of_mul_eq_one_left ca, inv_inv]
  rw [he]
  calc
    _ = a * v * (a⁻¹*a⁻¹) * v * a := by group
    _ = v⁻¹ * (v*a)^3 := by rw [ha, pow_succ, pow_two]; group
    _ = v := by rw [norm, mul_one, inv_eq_of_mul_eq_one_right (D.diagonal_sq v hv.1 hv.2)]

/-- A conjugator in the adjoint group can be corrected by a lift centralizing
the target involution, as long as source and target are in the same inner coset. -/
theorem correct_conjugator {a b : MulAut (Projective F)}
    (hcoset : D.π a = D.π b) (hsq : b*b = 1)
    (hi : D.π b * D.π (graphRotation F) * (D.π b)⁻¹ = (D.π (graphRotation F))⁻¹)
    (lifts : ∀ y ∈ D.diagonal, ∃ t, D.π t = y ∧ Commute t (b*t*b⁻¹))
    (conj : ∃ c ∈ D.inndiag, c*a*c⁻¹ = b) :
    InnerConjugate a b := by
  obtain ⟨c, hc, he⟩ := conj
  have hb : Commute (D.π b) (D.π c) := by
    have e := congrArg D.π he
    rw [map_mul, map_mul, map_inv, hcoset] at e
    exact (mul_inv_eq_iff_eq_mul.mp e).symm
  obtain ⟨y, hy, e⟩ := D.diagonal_norm hc hb hi
  obtain ⟨t, ht, com⟩ := lifts y hy
  let k := t * (b*t*b⁻¹)
  have hk : D.π k = D.π c := by
    simp only [k, map_mul, map_inv, ht, e]
  have kc : b*k*b⁻¹ = k := by
    calc
      _ = (b*t*b⁻¹) * ((b*b)*t*(b*b)⁻¹) := by unfold k; group
      _ = _ := by rw [hsq, one_mul, inv_one, mul_one, ← com.eq]
  have inn : k⁻¹*c ∈ D.π.ker := by simp [MonoidHom.mem_ker, hk]
  rw [D.kernel] at inn
  obtain ⟨g,hg⟩ := inn
  refine ⟨g, ?_⟩
  rw [hg]
  calc
    _ = k⁻¹*(c*a*c⁻¹)*k := by group
    _ = b := by rw [he, mul_assoc, mul_inv_eq_iff_eq_mul.mp kc]; group

end Doro.D4.OuterData
