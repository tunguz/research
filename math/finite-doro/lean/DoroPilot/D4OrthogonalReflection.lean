import DoroPilot.D4DiagramFrame
import DoroPilot.D4Pinning

/-! # The orthogonal representative of the pinned graph involution

In the vector model this is the symmetry with respect to the norm-one
base vector, including in characteristic two.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private def swapAction (x : Vector F) : Vector F :=
  ![-x 4,x 1,x 2,x 3,-x 0,x 5,x 6,x 7]

private theorem swapAction_involutive : Function.Involutive (swapAction (F := F)) := by
  intro x
  funext i
  fin_cases i <;> simp [swapAction]

/-- Exchange the first hyperbolic pair and negate both entries. -/
def signedSwap (F : Type*) [Field F] : Equiv.Perm (Vector F) where
  toFun := swapAction
  invFun := swapAction
  left_inv := swapAction_involutive
  right_inv := swapAction_involutive

theorem signedSwap_apply (x : Vector F) :
    signedSwap F x = ![-x 4,x 1,x 2,x 3,-x 0,x 5,x 6,x 7] := rfl

theorem signedSwap_inv (F : Type*) [Field F] : (signedSwap F)⁻¹ = signedSwap F := rfl

theorem signedSwap_sq (F : Type*) [Field F] : signedSwap F * signedSwap F = 1 :=
  Equiv.ext swapAction_involutive

theorem signedSwap_form (x : Vector F) : form (signedSwap F x) = form x := by
  simp [form, signedSwap_apply, mul_comm]

/-- The reflection formula with the polar form of the split quadratic form.
The denominator is one because the base vector has norm one. -/
theorem signedSwap_formula (x : Vector F) :
    signedSwap F x = x - (form (x + base) - form x - form base) • base := by
  funext i
  fin_cases i <;> simp [signedSwap_apply, form, base] <;> ring

theorem signedSwap_pin (n : Node) (o : Bool) (t : F) :
    (pinRoot n.swap o t).val = signedSwap F * (pinRoot n o t).val * (signedSwap F)⁻¹ := by
  apply Equiv.ext
  intro x
  funext i
  cases n <;> cases o <;> fin_cases i <;>
    simp [signedSwap_inv, Equiv.Perm.mul_apply, signedSwap_apply, Node.swap,
      pinRoot, pinPair, root, stepPerm, step, mate, Fin.reduceFinMk] <;> ring

/-- Conjugation by the norm-one reflection on matrices induces the pinned
graph automorphism on the simple quotient. -/
theorem graphReflection_lift (x : elementary F) :
    ∃ y : elementary F, y.val = signedSwap F * x.val * (signedSwap F)⁻¹ ∧
      QuotientGroup.mk' (scalarSubgroup F) y = graphReflection F (QuotientGroup.mk' _ x) := by
  have hx : x ∈ Subgroup.closure {g : elementary F | ∃ n o t, g = pinRoot n o t} :=
    by rw [closure_pinRoots]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨n,o,t,rfl⟩ := h
    exact ⟨pinRoot n.swap o t, signedSwap_pin n o t, (graphReflection_pin n o t).symm⟩
  | one => exact ⟨1, by simp, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c,hc,ec⟩ := ha
    obtain ⟨d,hd,ed⟩ := hb
    refine ⟨c*d, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, hc, hd]
      group
    · rw [map_mul, map_mul, map_mul, ec, ed]
  | inv a _ ha =>
    obtain ⟨b,hb,eb⟩ := ha
    refine ⟨b⁻¹, ?_, ?_⟩
    · rw [Subgroup.coe_inv, Subgroup.coe_inv, hb]
      group
    · rw [map_inv, map_inv, map_inv, eb]

end Doro.D4
