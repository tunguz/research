import DoroPilot.D4Vectors
import DoroPilot.PaigeAlgebra

/-! # The vector action of the split elementary orthogonal group on the norm-one quadric -/

namespace Doro.D4

open Zorn
variable {F : Type*} [Field F]

/-- Hyperbolic coordinates, with the negatives absorbed in the lower Zorn vector. -/
def coords (x : Zorn.Matrix F) : Vector F :=
  ![x.a,x.α.1,x.α.2.1,x.α.2.2,x.b,-x.β.1,-x.β.2.1,-x.β.2.2]

def matrixOf (v : Vector F) : Zorn.Matrix F :=
  ⟨v 0,(v 1,v 2,v 3),(-v 5,-v 6,-v 7),v 4⟩

@[simp] theorem coords_matrixOf (v : Vector F) : coords (matrixOf v) = v := by
  funext i; fin_cases i <;> simp [coords,matrixOf]

@[simp] theorem matrixOf_coords (x : Zorn.Matrix F) : matrixOf (coords x) = x := by
  ext <;> simp [coords,matrixOf]

@[simp] theorem norm_matrixOf (v : Vector F) : norm (matrixOf v) = form v := by
  simp [Zorn.norm,form,matrixOf,dot]; ring

@[simp] theorem coords_neg (x : Zorn.Matrix F) : coords (Zorn.neg x) = -coords x := by
  funext i; fin_cases i <;> simp [coords,Zorn.neg]

theorem step_neg (i j : Fin 8) (t : F) (x : Vector F) :
    step i j t (-x) = -step i j t x := by
  funext k
  by_cases h : i.val % 4 = j.val % 4
  · simp [step,h]
  · by_cases e : k = i <;> by_cases f : k = mate j <;> simp [step,h,e,f] <;> (try split) <;> ring

private theorem preserve (g : elementary F) :
    (∀ x, form (g.val x) = form x) ∧ (∀ x, g.val (-x) = -g.val x) := by
  obtain ⟨g,hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,j,t,rfl⟩ := h
    exact ⟨form_step i j t, step_neg i j t⟩
  | one => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    exact ⟨fun x => (ha.1 (b x)).trans (hb.1 x), fun x => (congrArg a (hb.2 x)).trans (ha.2 _)⟩
  | inv a _ ha =>
    constructor
    · intro x
      simpa using (ha.1 (a.symm x)).symm
    · intro x
      apply a.injective
      change a (a.symm (-x)) = a (-(a.symm x))
      rw [ha.2]; simp

def onUnit (g : elementary F) (x : NormOne F) : NormOne F :=
  ⟨matrixOf (g.val (coords x.val)), by
    rw [norm_matrixOf, (preserve g).1, ← norm_matrixOf, matrixOf_coords, x.property]⟩

theorem onUnit_sign (g : elementary F) (x : NormOne F) : onUnit g (sign x) = sign (onUnit g x) := by
  apply Subtype.ext
  apply (Function.LeftInverse.injective matrixOf_coords)
  change coords (matrixOf (g.val (coords (Zorn.neg x.val)))) =
    coords (Zorn.neg (matrixOf (g.val (coords x.val))))
  simp [(preserve g).2]

private def onPaige (g : elementary F) : Paige F → Paige F :=
  Quotient.map (onUnit g) (by
    intro x y h
    rcases h with e | e
    · exact Or.inl (congrArg (onUnit g) e)
    · exact Or.inr ((congrArg (onUnit g) e).trans (onUnit_sign g y)))

private theorem onPaige_mul (g h : elementary F) (x : Paige F) :
    onPaige (g*h) x = onPaige g (onPaige h x) := by
  obtain ⟨x,rfl⟩ := project_surjective x
  apply congrArg project
  apply Subtype.ext
  change matrixOf (g.val (h.val (coords x.val))) =
    matrixOf (g.val (coords (matrixOf (h.val (coords x.val)))))
  simp

private theorem onPaige_one (x : Paige F) : onPaige (1 : elementary F) x = x := by
  obtain ⟨x,rfl⟩ := project_surjective x
  exact congrArg project (Subtype.ext (matrixOf_coords x.val))

/-- Restriction of the vector action to projective norm-one points. -/
def restrictPaige (F : Type*) [Field F] : elementary F →* Equiv.Perm (Paige F) where
  toFun g := {
    toFun := onPaige g, invFun := onPaige g⁻¹
    left_inv x := by rw [← onPaige_mul, inv_mul_cancel, onPaige_one]
    right_inv x := by rw [← onPaige_mul, mul_inv_cancel, onPaige_one] }
  map_one' := Equiv.ext onPaige_one
  map_mul' g h := Equiv.ext (onPaige_mul g h)

@[simp] theorem restrict_project (g : elementary F) (x : NormOne F) :
    restrictPaige F g (project x) = project (onUnit g x) := rfl

theorem scalarSigns_fix (g : elementary F) (h : (∀ v, g.val v = v) ∨ (∀ v, g.val v = -v)) :
    restrictPaige F g = 1 := by
  ext a
  obtain ⟨x,rfl⟩ := project_surjective a
  change project (onUnit g x) = project x
  rw [project_eq_iff]
  rcases h with h | h
  · left; exact Subtype.ext ((congrArg matrixOf (h _)).trans (matrixOf_coords x.val))
  · right
    apply Subtype.ext
    change matrixOf (g.val (coords x.val)) = Zorn.neg x.val
    rw [h, ← coords_neg, matrixOf_coords]

end Doro.D4
