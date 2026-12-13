import DoroPilot.ClassifiedGeneration
import DoroPilot.LoopAlgebra

/-!
# The Moufang loop of projective norm-one split octonions

The Zorn multiplication used to define `Paige F` satisfies the Moufang identity.
The conjugate matrix gives the inverse on the norm-one locus. All identities are over
an arbitrary field, including characteristic two.
-/

namespace Doro.Zorn

variable {F : Type*} [Field F]

/-- The standard split-octonion conjugation. -/
def bar (x : Matrix F) : Matrix F := ⟨x.b, -x.α, -x.β, x.a⟩

theorem norm_bar (x : Matrix F) : norm (bar x) = norm x := by
  dsimp [norm, dot, bar]; ring

@[simp] theorem bar_bar (x : Matrix F) : bar (bar x) = x := by
  ext <;> simp [bar]

theorem one_matrix_mul (x : Matrix F) : mul oneMatrix x = x := by
  ext <;> dsimp [mul, dot, oneMatrix, scale, cross] <;> ring

theorem mul_one_matrix (x : Matrix F) : mul x oneMatrix = x := by
  ext <;> dsimp [mul, dot, oneMatrix, scale, cross] <;> ring

private def scalarMul (s : F) (x : Matrix F) : Matrix F :=
  ⟨s*x.a, scale s x.α, scale s x.β, s*x.b⟩

private theorem scalarMul_one (x : Matrix F) : scalarMul 1 x = x := by
  ext <;> simp [scalarMul, scale]

private theorem bar_mul_left (x y : Matrix F) :
    mul (bar x) (mul x y) = scalarMul (norm x) y := by
  ext <;> dsimp [norm, scalarMul, mul, dot, bar, scale, cross] <;> ring

private theorem bar_mul_right (x y : Matrix F) :
    mul (mul y x) (bar x) = scalarMul (norm x) y := by
  ext <;> dsimp [norm, scalarMul, mul, dot, bar, scale, cross] <;> ring

set_option maxHeartbeats 2400000 in
/-- The Moufang law in the split octonion algebra, before restriction or projectivization. -/
theorem matrix_moufang (x y z : Matrix F) :
    mul (mul x y) (mul z x) = mul (mul x (mul y z)) x := by
  ext <;> dsimp [mul, dot, scale, cross] <;> ring

/-- Conjugation on norm-one split octonions. -/
def adjoint (x : NormOne F) : NormOne F := ⟨bar x.val, (norm_bar _).trans x.property⟩

@[simp] theorem adjoint_adjoint (x : NormOne F) : adjoint (adjoint x) = x :=
  Subtype.ext (bar_bar _)

private theorem left_cancel_adjoint (x y : NormOne F) : adjoint x * (x * y) = y := by
  apply Subtype.ext
  rw [show (adjoint x * (x*y)).val = scalarMul (norm x.val) y.val from bar_mul_left _ _,
    x.property, scalarMul_one]

private theorem right_cancel_adjoint (x y : NormOne F) : (y * x) * adjoint x = y := by
  apply Subtype.ext
  rw [show ((y*x) * adjoint x).val = scalarMul (norm x.val) y.val from bar_mul_right _ _,
    x.property, scalarMul_one]

instance normOneMoufangLoop : MoufangLoop (NormOne F) where
  one_mul x := Subtype.ext (one_matrix_mul _)
  mul_one x := Subtype.ext (mul_one_matrix _)
  left_bij x := ⟨Function.LeftInverse.injective (g := fun y => adjoint x * y) (left_cancel_adjoint x), (by
    intro y; exact ⟨adjoint x * y, by simpa using left_cancel_adjoint (adjoint x) y⟩)⟩
  right_bij x := ⟨Function.LeftInverse.injective (g := fun y => y * adjoint x) (right_cancel_adjoint x), (by
    intro y; exact ⟨y * adjoint x, by simpa using right_cancel_adjoint (adjoint x) y⟩)⟩
  moufang x y z := Subtype.ext (matrix_moufang _ _ _)

/-- The projection is the canonical sign quotient and preserves the existing product. -/
@[simp] theorem project_mul (x y : NormOne F) : project (x*y) = project x * project y := rfl

@[simp] theorem project_one : project (1 : NormOne F) = 1 := rfl

theorem project_eq_iff (x y : NormOne F) :
    project x = project y ↔ x = y ∨ x = sign y := Quotient.eq

theorem project_surjective : Function.Surjective (project (F := F)) := Quotient.exists_rep

instance paigeMoufangLoop : MoufangLoop (Paige F) where
  one_mul x := by
    obtain ⟨u,rfl⟩ := project_surjective x
    exact congrArg project (Loop.one_mul u)
  mul_one x := by
    obtain ⟨u,rfl⟩ := project_surjective x
    exact congrArg project (Loop.mul_one u)
  left_bij x := by
    obtain ⟨u,rfl⟩ := project_surjective x
    have inv (a b : NormOne F) : project (adjoint a) * (project a * project b) = project b :=
      congrArg project (left_cancel_adjoint a b)
    have inside : Function.LeftInverse (fun y => project (adjoint u) * y)
        (fun y => project u * y) := by
      intro y; obtain ⟨b,rfl⟩ := project_surjective y; exact inv _ _
    refine ⟨inside.injective, ?_⟩
    intro y
    obtain ⟨b,rfl⟩ := project_surjective y
    exact ⟨project (adjoint u) * project b, by simpa only [adjoint_adjoint] using inv (adjoint u) b⟩
  right_bij x := by
    obtain ⟨u,rfl⟩ := project_surjective x
    have inv (a b : NormOne F) : (project b * project a) * project (adjoint a) = project b :=
      congrArg project (right_cancel_adjoint a b)
    have inside : Function.LeftInverse (fun y => y * project (adjoint u))
        (fun y => y * project u) := by
      intro y; obtain ⟨b,rfl⟩ := project_surjective y; exact inv _ _
    refine ⟨inside.injective, ?_⟩
    intro y
    obtain ⟨b,rfl⟩ := project_surjective y
    exact ⟨project b * project (adjoint u), by simpa only [adjoint_adjoint] using inv (adjoint u) b⟩
  moufang x y z := by
    obtain ⟨a,rfl⟩ := project_surjective x
    obtain ⟨b,rfl⟩ := project_surjective y
    obtain ⟨c,rfl⟩ := project_surjective z
    exact congrArg project (MoufangLoop.moufang a b c)

theorem loopInv_project (x : NormOne F) : loopInv (project x) = project (adjoint x) := by
  apply loopInv_eq_of_mul_eq_one_left
  exact congrArg project (by simpa only [Loop.mul_one] using left_cancel_adjoint x 1)

end Doro.Zorn
