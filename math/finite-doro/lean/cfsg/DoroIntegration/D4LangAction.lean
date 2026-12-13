import DoroPilot.AdjointLang

/-! Realize an automorphism subgroup inside a geometric group by the
compatibility of the conjugation action on an embedded finite group. -/

namespace Doro.Imported.D4Lang

variable {B A : Type} [Group B] [Group A]

/-- Realization needs only a faithful comparison of actions. There is no
a priori choice of representatives of the diagonal cosets. -/
theorem langData_of_action (H : Subgroup (MulAut B)) (b : MulAut B) (τ : MulAut A)
    (j : B → A) (hj : Function.Injective j)
    (hz : ∀ x : A, (∀ t, x * j t = j t * x) → x = 1)
    (acts : ∀ t, j (b t) = τ (j t))
    (rep : ∀ x ∈ H, ∃ y : A, τ (τ y) = y ∧ ∀ t, j (x t) = y * j t * y⁻¹)
    (fixed : ∀ y : A, τ (τ y) = y → ∃ x ∈ H, ∀ t, j (x t) = y * j t * y⁻¹)
    (surj : Function.Surjective (fun y => y⁻¹ * τ y)) :
    LangData H b := by
  have uniq : ∀ u v : A, (∀ t, u * j t * u⁻¹ = v * j t * v⁻¹) → u = v := by
    intro u v huv
    apply inv_mul_eq_one.mp
    apply hz
    intro t
    calc
      u⁻¹ * v * j t = u⁻¹ * (v * j t * v⁻¹) * v := by group
      _ = j t * (u⁻¹ * v) := by rw [← huv]; group
  choose f hf h using fun x : H => rep x.val x.property
  let i : H →* A := {
    toFun := f
    map_one' := by
      apply uniq
      intro t
      rw [← h, one_mul, inv_one, mul_one]
      rfl
    map_mul' := by
      intro x y
      apply uniq
      intro t
      rw [← h]
      change j (x.val (y.val t)) = _
      rw [h, h]
      group
  }
  refine ⟨A, inferInstance, τ, i, ?_, ?_, ?_, surj⟩
  · intro x y he
    change f x = f y at he
    apply Subtype.ext
    apply MulEquiv.ext
    intro t
    apply hj
    rw [h, h, he]
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := fixed y hy
      refine ⟨⟨x,hx⟩, uniq _ _ ?_⟩
      intro t
      exact (h ⟨x,hx⟩ t).symm.trans (hxy t)
    · rintro ⟨x, rfl⟩
      exact hf x
  · intro x z
    change τ (f x) = f z ↔ b * x.val * b⁻¹ = z.val
    rw [mul_inv_eq_iff_eq_mul]
    have eq (t : B) : j (b (x.val t)) = τ (f x) * j (b t) * (τ (f x))⁻¹ := by
      rw [acts, h, map_mul, map_mul, map_inv, acts]
    constructor
    · intro he
      apply MulEquiv.ext
      intro t
      apply hj
      change j (b (x.val t)) = j (z.val (b t))
      rw [eq, he, h]
    · intro he
      apply uniq
      intro t
      obtain ⟨s,rfl⟩ := b.surjective t
      rw [← eq, ← h]
      exact congrArg j (DFunLike.congr_fun he s)

end Doro.Imported.D4Lang
