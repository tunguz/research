import DoroPilot.D4OrthogonalDet

/-! # Rank of a member of the reflection coset minus the identity -/

namespace Doro.D4

variable {F : Type*} [Field F]

/-- Rank of the linear map represented by the given coset element minus the identity. -/
noncomputable def rankShift (x : elementary F) : ℕ :=
  Module.finrank F (LinearMap.range ((elementary_signedSwap_det x).choose - LinearMap.id))

theorem rankShift_eq (x : elementary F) (L : Vector F →ₗ[F] Vector F)
    (h : ∀ v, L v = (x.val * signedSwap F) v) :
    rankShift x = Module.finrank F (LinearMap.range (L - LinearMap.id)) := by
  have e : (elementary_signedSwap_det x).choose = L := by
    exact LinearMap.ext fun v => ((elementary_signedSwap_det x).choose_spec.1 v).trans (h v).symm
  rw [rankShift, e]

end Doro.D4
