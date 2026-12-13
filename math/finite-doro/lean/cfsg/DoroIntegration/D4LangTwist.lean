import DoroIntegration.D4LangReflection
import DoroIntegration.D4Index

/-! The graph–field automorphism on geometric points, its square, and
the compatibility with the eight signed generators of the projective model. -/

namespace Doro.Imported.D4Lang

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups CFSG.StandardType.F4ExplicitPos.LangPosition

noncomputable section

variable {K L : Type} [Field K] [Field L]

def incl (ι : K →+* L) : adjointGroup .D4 K →* adjointGroup .D4 L :=
  ((baseChangeGL ι).comp (adjointGroup .D4 K).subtype).codRestrict _
    fun g => baseChangeGL_mem_adjointGroup ι g.property

theorem incl_injective (ι : K →+* L) : Function.Injective (incl ι) := by
  intro x y h
  exact Subtype.ext (baseChangeGL_injective ι (congrArg Subtype.val h))

theorem incl_x (ι : K →+* L) (i : Fin Tag.D4.rank) (c : K) :
    incl ι (xElement (τ := .D4) i c) = xElement (τ := .D4) i (ι c) :=
  Subtype.ext (baseChangeGL_xUnit ι i c)

theorem incl_y (ι : K →+* L) (i : Fin Tag.D4.rank) (c : K) :
    incl ι (yElement (τ := .D4) i c) = yElement (τ := .D4) i (ι c) :=
  Subtype.ext (baseChangeGL_yUnit ι i c)

variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

variable (L) in
def twist : MulAut (adjointGroup .D4 L) :=
  frobTwistAut p k (reflectionMap L) (reflectionMap_normalizes L)

theorem twist_x (i : Fin Tag.D4.rank) (c : L) :
    twist L p k (xElement (τ := .D4) i c) =
      xElement (τ := .D4) (reflection i) (c ^ p ^ k) := by
  apply Subtype.ext
  change frobTwistGL Tag.D4 L p k (reflectionMap L) (xUnit .D4 L i c) =
    xUnit .D4 L (reflection i) (c ^ p ^ k)
  rw [frobTwistGL_apply, entrywiseFrobGL_xUnit_no117, reflectionMap_x]

theorem twist_y (i : Fin Tag.D4.rank) (c : L) :
    twist L p k (yElement (τ := .D4) i c) =
      yElement (τ := .D4) (reflection i) (c ^ p ^ k) := by
  apply Subtype.ext
  change frobTwistGL Tag.D4 L p k (reflectionMap L) (yUnit .D4 L i c) =
    yUnit .D4 L (reflection i) (c ^ p ^ k)
  rw [frobTwistGL_apply, entrywiseFrobGL_yUnit_no117, reflectionMap_y]

theorem twist_square (g : adjointGroup .D4 L) :
    (twist L p k (twist L p k g)).val = entrywiseFrobGL .D4 L p (k+k) g.val := by
  have ht : twist L p k * twist L p k =
      entrywiseAdjointAut .D4 (iterateFrobeniusEquiv L p (k+k)) := by
    apply mulAut_ext_adjX_adjY
    · intro i c
      change twist L p k (twist L p k (xElement (τ := .D4) i c)) = _
      rw [twist_x, twist_x, reflection_sq, ← pow_mul, ← pow_add]
      exact Subtype.ext (entrywiseFrobGL_xUnit_no117 p (k+k) i c).symm
    · intro i c
      change twist L p k (twist L p k (yElement (τ := .D4) i c)) = _
      rw [twist_y, twist_y, reflection_sq, ← pow_mul, ← pow_add]
      exact Subtype.ext (entrywiseFrobGL_yUnit_no117 p (k+k) i c).symm
  rw [← MulAut.mul_apply, ht]
  rfl

end

end Doro.Imported.D4Lang
