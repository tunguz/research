import DoroPilot.D4OrthogonalDet
import DoroPilot.D4Center

/-!
# An improper isometry cannot square to minus the identity in odd characteristic

For an isometry L with L² = -1 the adjoint of 1+L is 1-L. Their determinants
agree and are nonzero since (1+L)(1-L) = 2. Then L(1-L) = 1+L gives det L = 1.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

def pairing (F : Type*) [Field F] : Vector F →ₗ[F] Module.Dual F (Vector F) where
  toFun x := {
    toFun := fun y => form (x+y) - form x - form y
    map_add' := by intro y z; simp [form]; ring
    map_smul' := by intro k y; simp [form]; ring }
  map_add' := by intro x y; apply LinearMap.ext; intro z; simp [form]; ring
  map_smul' := by intro k x; apply LinearMap.ext; intro z; simp [form]; ring

theorem pairing_coord (x : Vector F) (i : Fin 8) :
    pairing F x (Pi.single (mate i) 1) = x i := by
  change form (x + Pi.single (mate i) 1) - form x - form (Pi.single (mate i) 1) = _
  fin_cases i <;> simp [form, mate, Fin.reduceFinMk] <;> ring

theorem pairing_injective : Function.Injective (pairing F) := by
  intro x y h
  funext i
  have e := DFunLike.congr_fun h (Pi.single (mate i) 1)
  rw [pairing_coord, pairing_coord] at e
  exact e

noncomputable def duality (F : Type*) [Field F] :
    Vector F ≃ₗ[F] Module.Dual F (Vector F) :=
  LinearEquiv.ofBijective (pairing F) ⟨pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pairing F)
      (by simp)).mp pairing_injective⟩

theorem det_one_of_square_neg (h2 : (2:F) ≠ 0) (L : Vector F →ₗ[F] Vector F)
    (iso : ∀ v, form (L v) = form v) (hs : ∀ v, L (L v) = -v) :
    LinearMap.det L = 1 := by
  let p := pairing F
  let e := duality F
  have pres (x y) : p (L x) (L y) = p x y := by
    change form (L x + L y) - form (L x) - form (L y) = form (x+y) - form x - form y
    rw [← map_add, iso, iso, iso]
  have adj (x y) : p x (L y) = -p (L x) y := by
    have h := pres (L x) y
    rw [hs, map_neg, LinearMap.neg_apply] at h
    simpa only [neg_neg] using congrArg Neg.neg h
  let U := LinearMap.id + L
  let V := LinearMap.id - L
  have inv : U.comp V = (2 : F) • (LinearMap.id : Vector F →ₗ[F] Vector F) := by
    apply LinearMap.ext
    intro x
    change (x - L x) + L (x - L x) = (2:F) • x
    rw [map_sub, hs, two_smul]; abel
  have hdet : LinearMap.det V ≠ 0 := by
    intro hz
    have h := congrArg LinearMap.det inv
    rw [LinearMap.det_comp, hz, mul_zero, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
    exact pow_ne_zero _ h2 h.symm
  have he : U.dualMap = e.toLinearMap.comp (V.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    change p x (y + L y) = p (x - L x) y
    rw [map_add, map_sub, LinearMap.sub_apply, adj, sub_eq_add_neg]
  have hu : LinearMap.det U = LinearMap.det V := by
    rw [← LinearMap.det_dualMap, he, LinearMap.det_conj]
  have hm : L.comp V = U := by
    apply LinearMap.ext
    intro x
    change L (x - L x) = x + L x
    rw [map_sub, hs, sub_neg_eq_add, add_comm]
  apply mul_right_cancel₀ hdet
  rw [one_mul, ← LinearMap.det_comp, hm, hu]

/-- Over fields of odd characteristic or characteristic zero the lift of
an involution in the reflection coset must itself have square one. -/
theorem signedSwap_square_ne_neg (h2 : (2 : F) ≠ 0) (x : elementary F) :
    (x.val * signedSwap F)^2 ≠ (negIdentity F).val := by
  intro hs
  obtain ⟨L,hl,hd,hi⟩ := elementary_signedSwap_det x
  have sq (v) : L (L v) = -v := by
    rw [hl, hl, ← Equiv.Perm.mul_apply, ← pow_two, hs, negIdentity_apply]
  have d := det_one_of_square_neg h2 L hi sq
  rw [hd] at d
  apply h2
  linear_combination -d

end Doro.D4
