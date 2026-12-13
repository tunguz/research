import DoroIntegration.D4Diagonal

/-! # Simple coroot elements in the elementary orthogonal group

The rank-one word w(t)w(−1) is diagonal on the eight vector coordinates.
This realizes the four columns of the Cartan matrix by inner automorphisms
on the pinned projective group, over any field.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private def weylWord (n : Node) (s : Fˣ) : elementary F :=
  pinRoot n false s.val * pinRoot n true (-(s⁻¹).val) * pinRoot n false s.val

private def coroot (n : Node) (s : Fˣ) : elementary F :=
  weylWord n s * weylWord n (-1)

private def corootCoords (s : Fˣ) : Node → Fin 4 → Fˣ
  | .central => ![1,s,s⁻¹,1]
  | .a => ![1,1,s,s]
  | .b => ![s,s⁻¹,1,1]
  | .c => ![s⁻¹,s⁻¹,1,1]

set_option maxHeartbeats 2500000 in
private theorem coroot_apply (n : Node) (s : Fˣ) (x : Vector F) (k : Fin 8) :
    (coroot n s).val x k = (diagonalEntry (corootCoords s n) k).val * x k := by
  cases n <;> fin_cases k <;>
    simp [coroot,weylWord,pinRoot,root,pinPair,stepPerm,step,mate,Fin.reduceFinMk,
      diagonalEntry,corootCoords,vectorWeight,Fin.prod_univ_four] <;> field_simp <;> ring

private def simpleScale (n : Node) (s : Fˣ) (m : Node) : Fˣ :=
  if n = m then s*s else if n = .central ∨ m = .central then s⁻¹ else 1

set_option maxHeartbeats 1200000 in
private theorem coroot_ratio (n : Node) (s : Fˣ) (m : Node) (o : Bool) :
    diagonalEntry (corootCoords s n) (pinPair m o).1 / diagonalEntry (corootCoords s n) (pinPair m o).2 =
      if o then (simpleScale n s m)⁻¹ else simpleScale n s m := by
  cases n <;> cases m <;> cases o <;>
    simp [diagonalEntry,corootCoords,vectorWeight,Fin.prod_univ_four,simpleScale,pinPair,
      div_eq_mul_inv,mul_inv_rev]

private theorem coroot_pin (n : Node) (s : Fˣ) (m : Node) (o : Bool) (u : F) :
    coroot n s * pinRoot m o u =
      pinRoot m o ((if o then (simpleScale n s m)⁻¹ else simpleScale n s m).val * u) *
        coroot n s := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (coroot n s).val (step (pinPair m o).1 (pinPair m o).2 u x) =
    step (pinPair m o).1 (pinPair m o).2 _ ((coroot n s).val x)
  have h : (coroot n s).val x = fun k => (diagonalEntry (corootCoords s n) k).val * x k :=
    funext (coroot_apply n s x)
  rw [h, ← coroot_ratio,Units.val_div_eq_div_val]
  funext k
  rw [coroot_apply,diagonal_step]

private theorem coroot_projective (n : Node) (s : Fˣ) (m : Node) (o : Bool) (u : F) :
    MulAut.conj (QuotientGroup.mk' (scalarSubgroup F) (coroot n s)) (projectivePin m o u) =
      projectivePin m o ((if o then (simpleScale n s m)⁻¹ else simpleScale n s m).val * u) := by
  rw [MulAut.conj_apply, projectivePin, projectivePin, ← map_mul, coroot_pin,
    map_mul, mul_inv_cancel_right]

/-- The parameters of the simple roots obtained from four simple coroots. -/
def corootScalars (x y z w : Fˣ) (n : Node) : Fˣ :=
  match n with
  | .central => x^2 * y⁻¹ * z⁻¹ * w⁻¹
  | .a => x⁻¹ * y^2
  | .b => x⁻¹ * z^2
  | .c => x⁻¹ * w^2

theorem inner_of_coroot_scalars (a : MulAut (Projective F)) (x y z w : Fˣ)
    (h : ∀ n (o : Bool) u, a (projectivePin n o u) =
      projectivePin n o ((if o then (corootScalars x y z w n)⁻¹ else corootScalars x y z w n).val * u)) :
    a ∈ (MulAut.conj : Projective F →* MulAut (Projective F)).range := by
  refine ⟨QuotientGroup.mk' _ (coroot .central x * coroot .a y * coroot .b z * coroot .c w), ?_⟩
  simp only [map_mul]
  apply projectiveAut_ext
  intro n o u
  simp only [MulAut.mul_apply,coroot_projective,h,← mul_assoc,← Units.val_mul]
  apply congrArg (projectivePin n o)
  apply congrArg (· * u)
  apply congrArg Units.val
  cases n <;> cases o <;> simp [simpleScale,corootScalars,pow_two] <;> ac_rfl

end Doro.D4
