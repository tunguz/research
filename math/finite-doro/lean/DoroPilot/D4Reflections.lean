import DoroPilot.D4VectorSymmetry
import DoroPilot.D4Transitivity
import DoroPilot.D4Similitude

/-!
# Products of orthogonal reflections of equal norm

Simultaneously scale the two reflecting vectors to the unit quadric by a
similitude normalizing the elementary group. There the pinned reflection
and transitivity give the result. This also covers symmetries in characteristic two.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

/-- The symmetry in a nonsingular vector, called a reflection in odd characteristic. -/
def IsSymmetry (r : Equiv.Perm (Vector F)) (v : Vector F) : Prop :=
  form v ≠ 0 ∧ ∀ x, r x = x - (pairing F v x / form v) • v

theorem IsSymmetry.unique {r s : Equiv.Perm (Vector F)} {v : Vector F}
    (hr : IsSymmetry r v) (hs : IsSymmetry s v) : r = s :=
  Equiv.ext (fun x => (hr.2 x).trans (hs.2 x).symm)

theorem signedSwap_isSymmetry (F : Type*) [Field F] :
    IsSymmetry (signedSwap F) base := by
  have h : form (base : Vector F) = 1 := by simp [form,base]
  refine ⟨by rw [h]; exact one_ne_zero, ?_⟩
  intro x
  rw [← symmetry_base, symmetry_apply, h, div_one]

/-- Conjugate a symmetry by a similitude. -/
theorem IsSymmetry.map {r : Equiv.Perm (Vector F)} {v : Vector F} (hr : IsSymmetry r v)
    (p : Equiv.Perm (Vector F)) (L : Vector F →ₗ[F] Vector F) (e : ∀ x, L x = p x)
    (a : F) (ha : a ≠ 0) (hf : ∀ x, form (p x) = a * form x) :
    IsSymmetry (p * r * p⁻¹) (p v) := by
  refine ⟨by rw [hf]; exact mul_ne_zero ha hr.1, ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := p.surjective y
  have hp : pairing F (p v) (p x) = a * pairing F v x := by
    rw [pairing_def, pairing_def, ← e, ← e, ← map_add, e, e, e, hf, hf, hf]
    ring
  simp only [Equiv.Perm.mul_apply, show p⁻¹ (p x) = x from p.symm_apply_apply x, hr.2, hp, hf,
    mul_div_mul_left _ _ ha]
  rw [← e, map_sub, map_smul, e, e]

theorem IsSymmetry.commute {r : Equiv.Perm (Vector F)} {v : Vector F} (hr : IsSymmetry r v)
    (p : Equiv.Perm (Vector F)) (L : Vector F →ₗ[F] Vector F) (e : ∀ x, L x = p x)
    (hf : ∀ x, form (L x) = form x) (fixed : p v = v) : Commute p r := by
  have h := hr.map p L e 1 one_ne_zero (by intro x; rw [one_mul, ← e, hf])
  rw [fixed] at h
  exact mul_inv_eq_iff_eq_mul.mp (h.unique hr)

private theorem scaled_orbit (a : Fˣ) (v : Vector F) (h : form v = a.val) :
    ∃ g : elementary F, scaleBottom a (g.val base) = v := by
  obtain ⟨w,rfl⟩ := (scaleBottom a).surjective v
  have hw : form w = 1 := by
    rw [scaleBottom_form] at h
    exact mul_left_cancel₀ a.ne_zero (h.trans (mul_one _).symm)
  obtain ⟨g,hg⟩ := transitive_on_unit w hw (fun z => ∃ g : elementary F, g.val base = z)
    ⟨1,rfl⟩ (by rintro i j t _ ⟨g,rfl⟩; exact ⟨root i j t * g,rfl⟩)
  exact ⟨g, congrArg (scaleBottom a) hg⟩

private theorem scaled_class (a : Fˣ) (v : Vector F) (h : form v = a.val) :
    ∃ g : elementary F, IsSymmetry
      (scaleBottom a * (g.val * signedSwap F * g.val⁻¹) * (scaleBottom a)⁻¹) v := by
  obtain ⟨g,rfl⟩ := scaled_orbit a v h
  obtain ⟨L,he,_,hf⟩ := elementary_det g
  obtain ⟨M,hm⟩ := scaleBottom_linear a
  have hg := (signedSwap_isSymmetry F).map g.val L he 1 one_ne_zero
    (by intro x; rw [one_mul, ← he, hf])
  exact ⟨g,hg.map _ M hm a a.ne_zero (scaleBottom_form a)⟩

theorem exists_symmetry (v : Vector F) (h : form v ≠ 0) :
    ∃ r, IsSymmetry r v := by
  obtain ⟨g,hg⟩ := scaled_class (Units.mk0 _ h) v rfl
  exact ⟨_,hg⟩

/-- Two symmetries with the same norm represent the same elementary coset. -/
theorem IsSymmetry.same_coset {r s : Equiv.Perm (Vector F)} {v w : Vector F}
    (hr : IsSymmetry r v) (hs : IsSymmetry s w) (h : form w = form v) :
    r * s⁻¹ ∈ elementary F := by
  let a := Units.mk0 _ hr.1
  obtain ⟨g,hg⟩ := scaled_class a v rfl
  obtain ⟨k,hk⟩ := scaled_class a w h
  obtain ⟨l,hl,_⟩ := graphReflection_lift (g⁻¹ * k)
  obtain ⟨u,hu⟩ := scaleBottom_normalize a (g*l*k⁻¹)
  rw [hr.unique hg, hs.unique hk]
  convert u.property using 1
  rw [hu, Subgroup.coe_mul, Subgroup.coe_mul, hl, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_inv]
  group

end Doro.D4
