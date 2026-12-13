import DoroPilot.D4Reflections
import DoroPilot.D4FixedNorm
import DoroPilot.D4SmallRank
import DoroPilot.D4OrthogonalClasses

/-!
# Using the ordinary orthogonal group involution table

The fixed space of an isometry with displacement rank at most three
represents every scalar. A reflection conjugating that isometry can therefore
be corrected by a commuting reflection of the same norm. Applying this
successively changes an orthogonal conjugator into an elementary one.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

/-- The group of products of symmetries, expressed by words. -/
inductive SymmetryWord : Equiv.Perm (Vector F) → Prop where
  | one : SymmetryWord 1
  | cons {r p : Equiv.Perm (Vector F)} {v : Vector F} :
      IsSymmetry r v → SymmetryWord p → SymmetryWord (r * p)

/-- Orthogonal generation by symmetries in the split space of dimension eight. -/
def OrthogonalGeneration (F : Type*) [Field F] : Prop :=
  ∀ g : Vector F ≃ₗ[F] Vector F, (∀ v, form (g v) = form v) → SymmetryWord g.toEquiv

/-- The ordinary O-class table needed here. In odd characteristic the coset
fixes the spinor norm. In characteristic two the two ranks are odd. -/
def OrthogonalRankTable (F : Type*) [Field F] : Prop :=
  ∀ x y : elementary F, (x.val * signedSwap F)^2 = 1 → (y.val * signedSwap F)^2 = 1 →
    (rankShift x = 1 ∨ rankShift x = 3) → rankShift x = rankShift y →
    ∃ g : Vector F ≃ₗ[F] Vector F, (∀ v, form (g v) = form v) ∧
      g.toEquiv * (x.val * signedSwap F) * g.toEquiv⁻¹ = y.val * signedSwap F

/-- An orthogonal conjugator can be replaced by an elementary conjugator
for any isometry whose displacement rank is less than four. -/
theorem SymmetryWord.adjust {p : Equiv.Perm (Vector F)} (hp : SymmetryWord p)
    (x : elementary F) (hr : rankShift x < 4) :
    ∃ g : elementary F, g.val * (x.val * signedSwap F) * g.val⁻¹ =
      p * (x.val * signedSwap F) * p⁻¹ := by
  induction hp with
  | one => exact ⟨1,rfl⟩
  | @cons r p v hv _ ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨L,hl,_,hi⟩ := elementary_signedSwap_det x
    obtain ⟨M,hm,_,hm'⟩ := elementary_det g
    rw [rankShift_eq x L hl] at hr
    obtain ⟨w,hw,hf⟩ := exists_fixed_norm L hr (form v)
    obtain ⟨s,hs⟩ := exists_symmetry w (hf ▸ hv.1)
    have hc := hs.commute _ L hl hi ((hl w).symm.trans hw)
    have ht := hs.map g.val M hm 1 one_ne_zero (by intro z; rw [one_mul, ← hm, hm'])
    have hmem := hv.same_coset ht (by rw [← hm, hm', hf])
    let k : elementary F := ⟨_,hmem⟩
    refine ⟨k*g, ?_⟩
    rw [Subgroup.coe_mul]
    calc
      _ = r * (g.val * (s⁻¹ * (x.val * signedSwap F) * s) * g.val⁻¹) * r⁻¹ := by
        simp only [k]; group
      _ = _ := by rw [mul_assoc s⁻¹, hc.eq, inv_mul_cancel_left, hg]; group

private theorem unsigned_of_equal_rank (gen : OrthogonalGeneration F) (table : OrthogonalRankTable F)
    (x y : elementary F) (hx : (x.val * signedSwap F)^2 = 1)
    (hy : (y.val * signedSwap F)^2 = 1) (hs : rankShift x = 1 ∨ rankShift x = 3)
    (he : rankShift x = rankShift y) :
    ∃ g : elementary F, g.val * (x.val * signedSwap F) * g.val⁻¹ = y.val * signedSwap F := by
  obtain ⟨g,hg,h⟩ := table x y hx hy hs he
  obtain ⟨u,hu⟩ := (gen g hg).adjust x (by omega)
  exact ⟨u,hu.trans h⟩

private theorem signed_of_equal_rank (gen : OrthogonalGeneration F) (table : OrthogonalRankTable F)
    {x y a b : elementary F} (ha : a = 1 ∨ a = negIdentity F) (hb : b = 1 ∨ b = negIdentity F)
    (hx : ((a*x).val * signedSwap F)^2 = 1) (hy : ((b*y).val * signedSwap F)^2 = 1)
    (hs : rankShift (a*x) = 1 ∨ rankShift (a*x) = 3)
    (he : rankShift (a*x) = rankShift (b*y)) : SignedConjugate x y := by
  obtain ⟨g,hg⟩ := unsigned_of_equal_rank gen table _ _ hx hy hs he
  have ca := (mem_center_iff_scalar a).mpr ha
  have cb := (mem_center_iff_scalar b).mpr hb
  refine ⟨g,a⁻¹*b,(mem_center_iff_scalar _).mp ((Subgroup.center _).mul_mem
    ((Subgroup.center _).inv_mem ca) cb), ?_⟩
  have cg : g.val * a.val = a.val * g.val := congrArg Subtype.val (Subgroup.mem_center_iff.mp ca g)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc a.val x.val, ← mul_assoc g.val, cg] at hg
  rw [Subgroup.coe_mul, Subgroup.coe_inv]
  calc
    _ = a.val⁻¹ * (a.val * g.val * (x.val * signedSwap F) * g.val⁻¹) := by group
    _ = _ := by rw [hg]; group

theorem orthogonalClasses_of_rank (gen : OrthogonalGeneration F) (table : OrthogonalRankTable F)
    (odd : ∀ x : elementary F, Odd (rankShift x)) : OrthogonalClasses F := by
  intro x y z hx hy hz
  obtain ⟨a,ha,ax,sx⟩ := small_rank x hx (odd x)
  obtain ⟨b,hb,by',sy⟩ := small_rank y hy (odd y)
  obtain ⟨c,hc,cz,sz⟩ := small_rank z hz (odd z)
  by_cases h : rankShift (a*x) = rankShift (b*y)
  · exact Or.inl (signed_of_equal_rank gen table ha hb ax by' sx h)
  right
  by_cases h' : rankShift (a*x) = rankShift (c*z)
  · exact Or.inl (signed_of_equal_rank gen table ha hc ax cz sx h')
  exact Or.inr (signed_of_equal_rank gen table hb hc by' cz sy (by omega))

end Doro.D4
