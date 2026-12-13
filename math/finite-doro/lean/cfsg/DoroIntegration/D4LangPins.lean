import DoroIntegration.D4LangTwist

/-! Compatibility of the graph–field twist with the signed projective pins. -/

namespace Doro.Imported.D4Lang

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

section

variable {K L : Type} [Field K] [Field L]
variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

theorem twist_acts (ι : K →+* L) (f : MulAut (Projective K))
    (hf : ∀ n o t, f (projectivePin n o t) = projectivePin n o (t ^ p ^ k))
    (e : Projective K ≃* adjointGroup .D4 K)
    (hx : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t)
    (hy : ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (pinIndex n) t)
    (g : Projective K) :
    incl ι (e ((graphReflection K * f) g)) = twist L p k (incl ι (e g)) := by
  let j := (incl ι).comp e.toMonoidHom
  let q := QuotientGroup.mk' (scalarSubgroup K)
  let index : Node → Fin Tag.D4.rank := fun n => pinIndex n
  have hx' : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (index n) t := hx
  have hy' : ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (index n) t := hy
  have hπ (n : Node) : index n.swap = reflection (index n) := by cases n <;> rfl
  have he : (j.comp (graphReflection K * f).toMonoidHom).comp q =
      ((twist L p k).toMonoidHom.comp j).comp q := by
    apply MonoidHom.eq_of_eqOn_dense (closure_pinRoots K)
    rintro _ ⟨n,o,t,rfl⟩
    change incl ι (e ((graphReflection K * f) (projectivePin n o t))) =
      twist L p k (incl ι (e (projectivePin n o t)))
    rw [MulAut.mul_apply, hf, graphReflection_pin]
    cases o
    · rw [hx', hx', incl_x, incl_x, twist_x, hπ, map_pow]
    · rw [hy', hy', incl_y, incl_y, twist_y, hπ, map_pow]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup K) g
  exact DFunLike.congr_fun he a

end

end Doro.Imported.D4Lang
