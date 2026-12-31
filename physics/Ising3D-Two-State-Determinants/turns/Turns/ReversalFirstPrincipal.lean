import Turns.ReversalFirstPhase
import Turns.ReversalFirstProjection
import Turns.CycleTracePrincipal

/-!
# Uniform principal equations at three

Remove exactly the minimal terms at poles one and two and the pure
ten-turn terms at pole eight. All unremoved words of the same bidegrees
carry an extra small factor, including those with unmatched cross-label
entries. This estimate is on the entire support of the infinite sum.
-/

noncomputable section
namespace Turns.ReversalFirst
open Leading.TraceWord

variable {F : Type*} [NormedField F] {x : Parameters F} {k : ℕ}

def pure (k : ℕ) (i : Index) : Prop :=
  ¬ extra (index i) ∧ removed k ((index i).countα + pairs (index i)) (index i).countγ

def Extracted (x : Parameters F) (k : ℕ) (t : F) : Prop :=
  HasSum (Set.indicator {i | pure k i} (residue x k)) (2 * (k:F) * t)

variable [IsUltrametricDist F]

theorem remainder_of_extraction {t : F} (hk : k = 1 ∨ k = 2 ∨ k = 8)
    (h₃ : ‖(3:F)‖ < 1) (ht : HasSum (residue x k) 0) (hext : Extracted x k t) :
    TraceRemainder x k (removed k) (-t) := by
  have hm : ‖2 * (k:F)‖ = 1 := by rw [norm_mul, Leading.norm_two h₃, Leading.selected_norm hk h₃, mul_one]
  have hne : 2 * (k:F) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hm
    exact zero_ne_one hm
  let f : Index → F := fun i => (2 * (k:F))⁻¹ * (residue x k i - Set.indicator {i | pure k i} (residue x k) i)
  have hf : HasSum f (-t) := by
    have hs := (ht.sub hext).mul_left ((2 * (k:F))⁻¹)
    rwa [mul_sub, mul_zero, inv_mul_cancel_left₀ hne, zero_sub] at hs
  refine ⟨Function.support f, f ∘ Subtype.val,
    (hasSum_subtype_iff_of_support_subset (Set.Subset.refl _)).mpr hf, ?_⟩
  rintro ⟨i,hi⟩
  change f i ≠ 0 at hi
  have hoff : ¬ pure k i := by
    intro hs
    exact hi (by dsimp [f]; rw [ Set.indicator_of_mem hs, sub_self, mul_zero])
  have he : f i = (2 * (k:F))⁻¹ * residue x k i := by
    dsimp [f]
    rw [Set.indicator_of_notMem hoff, sub_zero]
  rw [he] at hi
  have hc : (kernel i).coeff (-(k:ℤ)-1) ≠ 0 := by
    intro h
    rw [show -(k:ℤ)-1 = -((k+1:ℕ):ℤ) by omega] at h
    exact hi (by rw [residue, h, Int.cast_zero, zero_mul, mul_zero])
  refine ⟨index i, (2 * (k:F))⁻¹ * ((kernel i).coeff (-((k+1:ℕ):ℤ)) : F), ?_, ?_,
    supports_of_kernel hc, ?_⟩
  · change f i = _
    rw [he, residue, mul_assoc]
  · rw [norm_mul, norm_inv, hm, inv_one, one_mul]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  · intro hr
    by_contra h
    exact hoff ⟨h, hr⟩

theorem vanish_of_extraction (hx : x.Small) (h₃ : ‖(3:F)‖ < 1)
    (hp : ∀ k, HasSum (residue x k) 0)
    (he₁ : Extracted x 1 (Leading.singleAxisForm 1 x.α x.κ))
    (he₂ : Extracted x 2 (Leading.singleAxisForm 2 x.α x.κ))
    (he₈ : Extracted x 8 (Leading.twoAxisForm x.γ)) :
    x.α = 0 ∧ x.γ = 0 ∧ x.κ = 0 := by
  have h₁ := (remainder_of_extraction (by decide) h₃ (hp 1) he₁).remainder hx (by decide)
  have h₂ := (remainder_of_extraction (by decide) h₃ (hp 2) he₂).remainder hx (by decide)
  have h₈ := (remainder_of_extraction (by decide) h₃ (hp 8) he₈).remainder hx (by decide)
  rw [Leading.singleAxis_first] at h₁
  rw [Leading.singleAxis_second] at h₂
  rw [Leading.twoAxisForm_eq] at h₈
  have hκ : ‖x.κ‖ < 1 := by
    rw [Parameters.κ, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.xi.le).trans_lt hx.eta
  exact Leading.vanish h₃ hx.alpha hκ hx.gamma h₁ h₂ h₈

end Turns.ReversalFirst
