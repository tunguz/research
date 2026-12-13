import DoroPilot.D4OrthogonalDet

/-!
# Similitudes scaling one half of a hyperbolic basis

The weight of each coordinate times the weight of its mate is the
multiplier. This gives the same parameter ratio on both entries of
every elementary root matrix.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private def weight (a : Fˣ) (i : Fin 8) : Fˣ := if i.val < 4 then 1 else a

private theorem weight_mate (a : Fˣ) (i : Fin 8) :
    weight a i * weight a (mate i) = a := by
  fin_cases i <;> simp [weight, mate, Fin.reduceFinMk]

/-- Multiply each of the four lower coordinates by the same nonzero scalar. -/
def scaleBottom (a : Fˣ) : Equiv.Perm (Vector F) where
  toFun v i := (weight a i).val * v i
  invFun v i := ((weight a i)⁻¹).val * v i
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem scaleBottom_apply (a : Fˣ) (v : Vector F) (i : Fin 8) :
    scaleBottom a v i = if i.val < 4 then v i else a.val * v i := by
  by_cases h : i.val < 4 <;> simp [scaleBottom, weight, h]

theorem scaleBottom_inv (a : Fˣ) : (scaleBottom a)⁻¹ = scaleBottom a⁻¹ := by
  apply Equiv.ext
  intro x
  funext i
  change ((weight a i)⁻¹).val * x i = (weight a⁻¹ i).val * x i
  by_cases h : i.val < 4 <;> simp [weight, h]

theorem scaleBottom_form (a : Fˣ) (v : Vector F) :
    form (scaleBottom a v) = a.val * form v := by
  simp [form, scaleBottom_apply]
  ring

theorem scaleBottom_linear (a : Fˣ) :
    ∃ L : Vector F →ₗ[F] Vector F, ∀ v, L v = scaleBottom a v := by
  refine ⟨{ toFun := scaleBottom a, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro v w
    funext i
    simp [scaleBottom, mul_add]
  · intro c v
    funext i
    simp [scaleBottom, mul_left_comm]

private theorem scaleBottom_step (a : Fˣ) (i j : Fin 8) (t : F) :
    stepPerm i j ((weight a i / weight a j).val * t) =
      scaleBottom a * stepPerm i j t * (scaleBottom a)⁻¹ := by
  have e : weight a i / weight a j * weight a (mate i) = weight a (mate j) := by
    apply mul_left_cancel (a := weight a j)
    rw [← mul_assoc, mul_div_cancel, weight_mate, weight_mate]
  have h1 : (weight a i / weight a j).val * (weight a j).val = (weight a i).val :=
    congrArg Units.val (div_mul_cancel (weight a i) (weight a j))
  have h2 : (weight a i / weight a j).val * (weight a (mate i)).val =
      (weight a (mate j)).val := congrArg Units.val e
  apply mul_right_cancel (b := scaleBottom a)
  rw [mul_assoc, inv_mul_cancel, mul_one]
  apply Equiv.ext
  intro x
  funext k
  change step i j _ (scaleBottom a x) k = (weight a k).val * step i j t x k
  by_cases h : i.val % 4 = j.val % 4
  · simp only [step, h, ite_true]
    rfl
  by_cases ki : k = i
  · subst k
    simp only [step, h, ite_false, ite_true, scaleBottom, Equiv.coe_fn_mk]
    linear_combination (t * x j) * h1
  by_cases kj : k = mate j
  · subst k
    simp only [step, h, ki, ite_false, ite_true, scaleBottom, Equiv.coe_fn_mk]
    linear_combination -(t * x (mate i)) * h2
  · simp only [step, h, ki, kj, ite_false]
    rfl

/-- The similitude normalizes the elementary orthogonal group. -/
theorem scaleBottom_normalize (a : Fˣ) (g : elementary F) :
    ∃ h : elementary F, h.val = scaleBottom a * g.val * (scaleBottom a)⁻¹ := by
  rcases g with ⟨g,hg⟩
  change ∃ h : elementary F, h.val = scaleBottom a * g * (scaleBottom a)⁻¹
  induction hg using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,j,t,rfl⟩ := h
    exact ⟨root i j _, scaleBottom_step a i j t⟩
  | one => exact ⟨1, by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    refine ⟨x*y, ?_⟩
    rw [Subgroup.coe_mul, hx, hy]
    group
  | inv _ _ ha =>
    obtain ⟨x,hx⟩ := ha
    refine ⟨x⁻¹, ?_⟩
    rw [Subgroup.coe_inv, hx]
    group

end Doro.D4
