import DoroPilot.D4WallSpin

/-!
# Wall determinant under a codimension-one extension

The square class of a determinant is independent of the chosen basis.
Adjoining a vector of diagonal value one perpendicular on one side
gives a block triangular matrix whose determinant is unchanged.
-/

namespace Doro.D4

open Module

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

omit [FiniteDimensional F V] in
private theorem isSquare_of_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : LinearMap.BilinForm F V)
    (b : Basis ι F V) (c : Basis κ F V)
    (h : IsSquare (LinearMap.BilinForm.toMatrix b B).det) :
    IsSquare (LinearMap.BilinForm.toMatrix c B).det := by
  let e := b.indexEquiv c
  let b' := b.reindex e
  have eq : LinearMap.BilinForm.toMatrix b' B = Matrix.reindex e e (LinearMap.BilinForm.toMatrix b B) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b', Basis.reindex_apply]
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' c, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, eq, Matrix.det_reindex_self]
  rw [mul_right_comm]
  exact (IsSquare.mul_self _).mul h

/-- The square-determinant condition can be tested in any basis. -/
theorem squareDet_iff_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm F V)
    (b : Basis ι F V) : SquareDet B ↔ IsSquare (LinearMap.BilinForm.toMatrix b B).det :=
  ⟨isSquare_of_basis B (finBasis F V) b, isSquare_of_basis B b (finBasis F V)⟩

/-- Adjoining a one-dimensional block with determinant one preserves
the square-determinant condition. No symmetry hypothesis is needed. -/
theorem squareDet_augment (B : LinearMap.BilinForm F V) (C : LinearMap.BilinForm F W)
    (i : V →ₗ[F] W) (hi : Function.Injective i)
    (hd : finrank F W = finrank F V + 1) (h : ∀ v w, C (i v) (i w) = B v w)
    (u : W) (hu : C u u = 1) (hp : ∀ v, C (i v) u = 0) : SquareDet B ↔ SquareDet C := by
  let f := i.coprod (LinearMap.toSpanSingleton F W u)
  have hf : Function.Injective f := by
    rintro ⟨v,s⟩ ⟨w,t⟩ he
    change i v + s • u = i w + t • u at he
    have est : s = t := by
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hp,
        hu, smul_eq_mul, zero_add, mul_one] using congrArg (fun z => C z u) he
    subst t
    rw [hi (add_right_cancel he)]
  have dim : finrank F (V × F) = finrank F W := by rw [finrank_prod, finrank_self, hd]
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hf dim
  let b := finBasis F V
  let c := (b.prod (Basis.singleton Unit F)).map e
  have left (j) : c (Sum.inl j) = i (b j) := by
    rw [show c = (b.prod (Basis.singleton Unit F)).map e from rfl, Basis.map_apply]
    change f _ = _
    simp [f]
  have right (j) : c (Sum.inr j) = u := by
    rw [show c = (b.prod (Basis.singleton Unit F)).map e from rfl, Basis.map_apply]
    change f _ = _
    simp [f]
  let A : Matrix Unit (Fin (finrank F V)) F := Matrix.of fun _ j => C u (i (b j))
  have mat : LinearMap.BilinForm.toMatrix c C =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix b B) 0 A 1 := by
    ext j k
    cases j <;> cases k <;>
      simp [LinearMap.BilinForm.toMatrix_apply, left, right, h, hp, hu, A]
  rw [squareDet_iff_basis B b, squareDet_iff_basis C c, mat, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]

end Doro.D4
