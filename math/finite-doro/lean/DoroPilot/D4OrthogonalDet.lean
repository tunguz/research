import DoroPilot.D4OrthogonalReflection

/-!
# Determinants of the elementary orthogonal group and the pinned reflection

Each elementary step is the product of two transvections. The signed swap
is a rank-one change of the identity. These descriptions compute both
determinants over an arbitrary field, including characteristic two.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private def shear (i j : Fin 8) (t : F) : Vector F →ₗ[F] Vector F :=
  LinearMap.transvection (LinearMap.proj j) (Pi.single i t)

private theorem shear_apply (i j : Fin 8) (t : F) (v : Vector F) (k : Fin 8) :
    shear i j t v k = if k = i then v k + t * v j else v k := by
  by_cases h : k = i <;>
    simp [shear, LinearMap.transvection.apply, h, mul_comm]

private theorem shear_det {i j : Fin 8} (ne : i ≠ j) (t : F) :
    LinearMap.det (shear i j t) = 1 := by
  simp [shear, LinearMap.transvection.det, ne.symm]

private theorem step_det (i j : Fin 8) (t : F) :
    ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = step i j t v) ∧ LinearMap.det L = 1 := by
  by_cases h : i.val % 4 = j.val % 4
  · exact ⟨LinearMap.id, by simp [step, h], LinearMap.det_id⟩
  have ne : i ≠ j := by rintro rfl; exact h rfl
  have nem : mate j ≠ mate i := fun e => ne.symm (by simpa [mate_mate] using congrArg mate e)
  have cross : i ≠ mate j := by
    rintro rfl
    exact h (by fin_cases j <;> rfl)
  have fixed : j ≠ mate j := by fin_cases j <;> decide
  refine ⟨(shear i j t).comp (shear (mate j) (mate i) (-t)), ?_, ?_⟩
  · intro v
    funext k
    by_cases hi : k = i
    · subst k
      simp [shear_apply, step, h, cross, fixed]
    · simp [shear_apply, step, h, hi, sub_eq_add_neg]
  · rw [LinearMap.det_comp, shear_det ne, shear_det nem, one_mul]

/-- Every elementary orthogonal action is linear of determinant one. -/
theorem elementary_det (x : elementary F) :
    ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = x.val v) ∧ LinearMap.det L = 1 ∧
      ∀ v, form (L v) = form v := by
  rcases x with ⟨x, hx⟩
  change ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = x v) ∧ LinearMap.det L = 1 ∧
      ∀ v, form (L v) = form v
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨i,j,t,rfl⟩ := h
    obtain ⟨L, e, d⟩ := step_det i j t
    exact ⟨L,e,d, fun v => by rw [e, form_step]⟩
  | one => exact ⟨LinearMap.id, fun _ => rfl, LinearMap.det_id, fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L, e, d, hL⟩ := hx
    obtain ⟨M, f, r, hM⟩ := hy
    exact ⟨L.comp M, by simp [e, f], by rw [LinearMap.det_comp, d, r, one_mul],
      fun v => (hL _).trans (hM v)⟩
  | inv x _ hx =>
    obtain ⟨L, e, d, hL⟩ := hx
    let A := LinearEquiv.ofBijective L (by rw [show ⇑L = ⇑x from funext e]; exact x.bijective)
    let M := A.symm.toLinearMap
    have inv : ∀ v, L (M v) = v := A.apply_symm_apply
    refine ⟨M, ?_, ?_, ?_⟩
    · intro v
      apply x.injective
      rw [← e (M v), inv]
      exact (x.apply_symm_apply v).symm
    · have eq : L.comp M = LinearMap.id := LinearMap.ext inv
      simpa only [LinearMap.det_comp, d, one_mul, LinearMap.det_id] using congrArg LinearMap.det eq
    · intro v
      rw [← hL, inv]

/-- The signed swap is a linear map of determinant minus one. -/
theorem signedSwap_det (F : Type*) [Field F] :
    ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = signedSwap F v) ∧ LinearMap.det L = -1 := by
  let p (i : Fin 8) : Module.Dual F (Vector F) := LinearMap.proj i
  let f := -(p 0 + p 4)
  refine ⟨LinearMap.transvection f base, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> simp [signedSwap_apply, LinearMap.transvection.apply, f, p, base] <;> ring
  · rw [LinearMap.transvection.det]
    simp [f, p, base]

/-- The vector lift of a graph involution is an isometry of determinant minus one. -/
theorem elementary_signedSwap_det (x : elementary F) :
    ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = (x.val * signedSwap F) v) ∧
      LinearMap.det L = -1 ∧ ∀ v, form (L v) = form v := by
  obtain ⟨L,e,d,hL⟩ := elementary_det x
  obtain ⟨S,f,r⟩ := signedSwap_det F
  refine ⟨L.comp S, by simp [e,f], by rw [LinearMap.det_comp, d, r, one_mul], ?_⟩
  intro v
  rw [LinearMap.comp_apply, hL, f, signedSwap_form]

end Doro.D4
