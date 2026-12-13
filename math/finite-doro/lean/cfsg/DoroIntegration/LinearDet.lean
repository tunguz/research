import Mathlib

/-!
# Square determinants in the centralizer of a projective involution

If a linear operator T squares to a nonzero scalar, an independent pair x, Tx
spans a T-invariant plane. An explicit pair of dual coordinates gives a
T-equivariant projection onto that plane even in characteristic two. Scaling
on the plane realizes every square determinant. For a scalar T it suffices to
scale a single line.
-/

namespace Doro

open Matrix

private theorem commuting_square_det {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (T : V →ₗ[K] V) {a : K} (ha : a ≠ 0) (hT : ∀ x, T (T x) = a • x) (d : K) :
    ∃ C : V →ₗ[K] V, (∀ z, C (T z) = T (C z)) ∧ C.det = d ^ 2 := by
  by_cases h : ∀ x, ¬ LinearIndependent K ![x, T x]
  · obtain ⟨b, rfl⟩ := T.exists_eq_smul_id_of_forall_notLinearIndependent h
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
    refine ⟨LinearMap.transvection f ((d ^ 2 - 1) • x), fun z ↦ ?_, ?_⟩
    · exact map_smul _ b z
    · rw [LinearMap.transvection.det, map_smul, hf, smul_eq_mul, mul_one]
      ring
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hspan : x ∉ Submodule.span K {T x} := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    exact (linearIndependent_fin2.mp hx).2 r hr
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hspan inferInstance
  have hft : f (T x) = 0 := by
    rw [← Submodule.mem_bot K, ← hf]
    exact ⟨T x, Submodule.subset_span (Set.mem_singleton _), rfl⟩
  let φ := (f x)⁻¹ • f
  let ψ := a⁻¹ • φ.comp T
  have hφ : φ x = 1 := by simp [φ, hfx]
  have hφt : φ (T x) = 0 := by simp [φ, hft]
  have hψt (z : V) : ψ (T z) = φ z := by simp [ψ, hT, ha]
  have hswap (z : V) : φ (T z) = a * ψ z := by simp [ψ, ha]
  let A := LinearMap.transvection φ ((d - 1) • x)
  let B := LinearMap.transvection ψ ((d - 1) • T x)
  let C := A.comp B
  have ec (z : V) :
      C z = z + ψ z • ((d - 1) • T x) + φ z • ((d - 1) • x) := by
    simp [C, A, B, LinearMap.transvection.apply, hφt]
  refine ⟨C, fun z ↦ ?_, ?_⟩
  · rw [ec, ec, hψt, hswap]
    simp only [map_add, map_smul, hT]
    module
  · rw [LinearMap.det_comp, LinearMap.transvection.det, LinearMap.transvection.det,
      map_smul, map_smul, hψt, hφ, smul_eq_mul]
    ring

/-- Every square in the field unit group occurs as the determinant of an
invertible matrix centralizing a lift of a projective involution. -/
theorem exists_centralizer_square_det {n : ℕ} [NeZero n] {K : Type} [Field K]
    (t : GL (Fin n) K) (u : Kˣ)
    (hu : t * t = Matrix.GeneralLinearGroup.scalar (Fin n) u) (d : Kˣ) :
    ∃ c : GL (Fin n) K, Commute c t ∧ Matrix.GeneralLinearGroup.det c = d ^ 2 := by
  let T := Matrix.toLin' t.val
  have hT (x : Fin n → K) : T (T x) = (u : K) • x := by
    change t.val *ᵥ (t.val *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, hu, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    exact funext (Matrix.mulVec_diagonal _ _)
  obtain ⟨C, hC, hdet⟩ := commuting_square_det T u.ne_zero hT (d : K)
  let M := LinearMap.toMatrix' C
  have hM : M.det = (d : K) ^ 2 := (LinearMap.det_toMatrix' C).trans hdet
  let c : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M
    (by rw [hM]; exact pow_ne_zero _ d.ne_zero)
  refine ⟨c, ?_, ?_⟩
  · apply Units.ext
    change M * t.val = t.val * M
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul, show Matrix.toLinAlgEquiv' M = C from Matrix.toLin'_toMatrix' C]
    exact LinearMap.ext hC
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hM

end Doro
