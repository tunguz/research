import DoroIntegration.D4LangTwist
import CFSG.LieType.Chevalley.CLSOddE7RationalDerivedIndex
import CFSG.LieType.Chevalley.LangAdjointDiagonalLift

/-! The square of graph–field Frobenius has the full inner-diagonal group
as fixed points, including in characteristic two. -/

namespace Doro.Imported.D4Lang

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

noncomputable section

variable {K L : Type} [Field K] [Field L] [IsAlgClosed L]

def point (ι : K →+* L) (g : adjointGroup .D4 K) (d : Fin Tag.D4.rank → Kˣ) :
    adjointGroup .D4 L :=
  ⟨baseChangeGL ι (g.val * rootDiagUnit .D4 d), by
    rw [map_mul, baseChangeGL_rootDiagUnit]
    exact mul_mem (baseChangeGL_mem_adjointGroup _ g.property)
      (exceptional_Lang_adjoint_diagonal_lift _ _ _).1⟩

theorem point_action (ι : K →+* L) (g : adjointGroup .D4 K) (d : Fin Tag.D4.rank → Kˣ)
    (t : adjointGroup .D4 K) :
    incl ι ((MulAut.conj g * rootDiagAut .D4 K d) t) =
      point ι g d * incl ι t * (point ι g d)⁻¹ := by
  apply Subtype.ext
  change baseChangeGL ι (g.val * (rootDiagUnit .D4 d * t.val * (rootDiagUnit .D4 d)⁻¹) *
      g.val⁻¹) = baseChangeGL ι (g.val * rootDiagUnit .D4 d) * baseChangeGL ι t.val *
        (baseChangeGL ι (g.val * rootDiagUnit .D4 d))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  simp only [mul_inv_rev, mul_assoc]

variable [Finite K] [Algebra K L] [Algebra.IsAlgebraic K L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

theorem fixed_iff_point (hK : Nat.card K = p ^ (k + k)) (y : adjointGroup .D4 L) :
    twist L p k (twist L p k y) = y ↔
      ∃ g d, y = point (algebraMap K L) g d := by
  let Fr := iterateFrobenius L p (k+k)
  have hf (c : L) : Fr c = c ^ Nat.card K := by
    rw [hK]
    exact iterateFrobenius_def _ _ _
  rw [← Subtype.val_inj, twist_square]
  constructor
  · intro hy
    obtain ⟨d, _, ⟨u, hu, rfl⟩, he⟩ :=
      exists_rootDiagUnit_mul_of_frobenius_fixed .D4 Fr hf y.property hy
    refine ⟨rootDiagAut .D4 K d ⟨u,hu⟩, d, Subtype.ext ?_⟩
    rw [he, ← map_mul]
    change baseChangeGL (algebraMap K L) (rootDiagUnit .D4 d * u) =
      baseChangeGL (algebraMap K L)
        ((rootDiagUnit .D4 d * u * (rootDiagUnit .D4 d)⁻¹) * rootDiagUnit .D4 d)
    rw [inv_mul_cancel_right]
  · rintro ⟨g, d, rfl⟩
    exact units_map_entrywiseHom_baseChangeGL_algebraMap Fr hf _

end

end Doro.Imported.D4Lang
