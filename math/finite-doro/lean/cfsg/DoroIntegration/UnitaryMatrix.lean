import DoroIntegration.UnitaryDet
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeForm

/-!
# A unitary matrix correcting the determinant

Use the Hermitian form x* y on the standard coordinate space. Its isometries
are exactly the matrices in AxiomMath's unitary group with Gram matrix one.
The linear centralizer result therefore supplies an actual unitary matrix.
-/

namespace Doro.Imported

open Matrix
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

variable {ℓ f n : ℕ} {K : Type} [Field K] (h : UnitaryFieldData ℓ f K)

private noncomputable def unitaryDot :
    (Fin n → K) →ₛₗ[h.bar] (Fin n → K) →ₗ[K] K where
  toFun x := {
    toFun y := (h.bar ∘ x) ⬝ᵥ y
    map_add' _ _ := dotProduct_add _ _ _
    map_smul' t y := dotProduct_smul t _ y }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (h.bar ∘ (x + y)) ⬝ᵥ z = (h.bar ∘ x) ⬝ᵥ z + (h.bar ∘ y) ⬝ᵥ z
    rw [← add_dotProduct]
    exact congrArg (fun w => w ⬝ᵥ z) (funext fun i => map_add h.bar (x i) (y i))
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    change (h.bar ∘ (t • x)) ⬝ᵥ z = h.bar t • ((h.bar ∘ x) ⬝ᵥ z)
    rw [← smul_dotProduct]
    exact congrArg (fun w => w ⬝ᵥ z) (funext fun i => map_mul h.bar t (x i))

private theorem unitaryDot_hermitian (x y : Fin n → K) :
    unitaryDot h y x = h.bar (unitaryDot h x y) := by
  change (h.bar ∘ y) ⬝ᵥ x = h.bar ((h.bar ∘ x) ⬝ᵥ y)
  rw [RingHom.map_dotProduct, dotProduct_comm]
  exact congrArg (fun w => w ⬝ᵥ (h.bar ∘ y)) (funext fun i => (h.bar_bar (x i)).symm)

private theorem unitaryDot_single (i : Fin n) (z : Fin n → K) :
    unitaryDot h (Pi.single i 1) z = z i := by
  have he : h.bar ∘ Pi.single i 1 = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  change (h.bar ∘ Pi.single i 1) ⬝ᵥ z = _
  rw [he, single_dotProduct, one_mul]

private theorem unitaryDot_iff (A : GL (Fin n) K) :
    A ∈ primeFormUnitary h 1 ↔
      ∀ x y, unitaryDot h (A.val *ᵥ x) (A.val *ᵥ y) = unitaryDot h x y := by
  rw [mem_primeFormUnitary, Matrix.mul_one]
  have pairing (x y : Fin n → K) :
      unitaryDot h (A.val *ᵥ x) (A.val *ᵥ y) =
      unitaryDot h x (((A.val.map h.bar)ᵀ * A.val) *ᵥ y) := by
    change (h.bar ∘ (A.val *ᵥ x)) ⬝ᵥ (A.val *ᵥ y) = (h.bar ∘ x) ⬝ᵥ _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    exact congrArg (fun w => (A.val *ᵥ y) ⬝ᵥ w) (funext fun i => h.bar.map_mulVec A.val x i)
  constructor
  · intro hA x y
    rw [pairing, hA, Matrix.one_mulVec]
  · intro hA
    apply Matrix.ext_of_mulVec_single
    intro j
    funext i
    have he := hA (Pi.single i 1) (Pi.single j 1)
    rw [pairing, unitaryDot_single, unitaryDot_single] at he
    rw [Matrix.one_mulVec]
    exact he

theorem unitary_centralizer_det (hn : 1 ≤ n) (t : GL (Fin n) K)
    (ht : t ∈ primeFormUnitary h 1) (u : Kˣ)
    (hu : t * t = GeneralLinearGroup.scalar (Fin n) u)
    (d : Kˣ) (hd : h.norm (d : K) = 1) :
    ∃ c : GL (Fin n) K, c ∈ primeFormUnitary h 1 ∧ Commute c t ∧
      GeneralLinearGroup.det c = d ^ 2 := by
  let T := Matrix.toLin' t.val
  have hT (z : Fin n → K) : T (T z) = (u : K) • z := by
    change t.val *ᵥ (t.val *ᵥ z) = _
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, hu, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    exact funext (Matrix.mulVec_diagonal _ _)
  have hnd (z : Fin n → K) (hz : ∀ y, unitaryDot h y z = 0) : z = 0 := by
    funext i
    exact (unitaryDot_single h i z).symm.trans (hz _)
  have hx : ∃ x : Fin n → K, unitaryDot h x x ≠ 0 := by
    let i : Fin n := ⟨0, hn⟩
    exact ⟨Pi.single i 1, by rw [unitaryDot_single, Pi.single_eq_same]; exact one_ne_zero⟩
  have hd' : h.bar (d : K) * d = 1 := by rw [mul_comm]; exact hd
  obtain ⟨C, hc, hisom, hdet⟩ := unitary_centralizer (unitaryDot h) (unitaryDot_hermitian h)
    h.exists_bar_ne hnd hx T ((unitaryDot_iff h t).mp ht) u.ne_zero hT (d : K) hd'
  let M := LinearMap.toMatrix' C
  have hM : M.det = (d : K) ^ 2 := (LinearMap.det_toMatrix' C).trans hdet
  let c : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero M
    (by rw [hM]; exact pow_ne_zero _ d.ne_zero)
  refine ⟨c, (unitaryDot_iff h c).mpr ?_, ?_, ?_⟩
  · intro x y
    change unitaryDot h (M *ᵥ x) (M *ᵥ y) = _
    simpa only [M, LinearMap.toMatrix'_mulVec] using hisom x y
  · apply Units.ext
    change M * t.val = t.val * M
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul, show Matrix.toLinAlgEquiv' M = C from Matrix.toLin'_toMatrix' C]
    exact LinearMap.ext hc
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hM

end Doro.Imported
