import Turns.CycleTraceAtLow
import Turns.CycleTraceLowEight
import Turns.LeadingDecay
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Principal equations without grouping by monomial

Use the marked trace after t∂t and orbit reduction. Each coefficient in
the projected sum is an integer. Thus no divisibility assertion for the
unrooted logarithm is needed. Every remaining contribution has a trace
witness and division by 2k preserves its bound for k ∈ {1,2,8}.
-/
noncomputable section
namespace Turns.Leading.TraceWord

variable {F : Type*} [NormedField F]

theorem sum_selected (x : Parameters F) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 8) :
    HasSum (selectedSum x k)
      (2 * (k : F) * (if k = 8 then twoAxisForm x.γ else singleAxisForm k x.α x.κ)) := by
  by_cases h8 : k = 8
  · subst k
    rw [ite_eq_left rfl]
    exact sum_eight x
  rw [ite_eq_right h8]
  exact sum_low x k (by omega)

variable [IsUltrametricDist F]

theorem marked_remainder {x : Parameters F} {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 8)
    (h₃ : ‖(3:F)‖ < 1) (ht : HasSum (contribution x k) 0) :
    TraceRemainder x k (removed k)
      (0 - if k = 8 then twoAxisForm x.γ else singleAxisForm k x.α x.κ) := by
  have hm : ‖2 * (k:F)‖ = 1 := by rw [norm_mul, norm_two h₃, selected_norm hk h₃, mul_one]
  have hne : 2 * (k:F) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hm
    exact zero_ne_one hm
  let f : Index → F := fun i => (2 * (k:F))⁻¹ * (contribution x k i - selectedSum x k i)
  have hf : HasSum f (0 - if k = 8 then twoAxisForm x.γ else singleAxisForm k x.α x.κ) := by
    have hs := (ht.sub (sum_selected x k hk)).mul_left ((2 * (k:F))⁻¹)
    rwa [mul_sub, mul_zero, inv_mul_cancel_left₀ hne] at hs
  refine ⟨Function.support f, f ∘ Subtype.val,
    (hasSum_subtype_iff_of_support_subset (Set.Subset.refl _)).mpr hf, ?_⟩
  rintro ⟨i,hi⟩
  change f i ≠ 0 at hi
  have hoff : ¬ selected k i := by
    intro hs
    exact hi (by dsimp [f, selectedSum]; rw [ Set.indicator_of_mem hs, sub_self, mul_zero])
  have he : f i = (2 * (k:F))⁻¹ * contribution x k i := by
    dsimp [f, selectedSum]
    rw [Set.indicator_of_notMem hoff, sub_zero]
  rw [he] at hi
  refine ⟨index i, (2 * (k:F))⁻¹ * ((kernel i).coeff (-((k+1:ℕ):ℤ)) : F), ?_, ?_,
    (pole_of_contribution (right_ne_zero_of_mul hi)).1, ?_⟩
  · change f i = _
    rw [he, contribution, mul_assoc]
  · rw [norm_mul, norm_inv, hm, inv_one, one_mul]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  · intro hr
    by_contra h
    exact hoff ⟨h, hr⟩

theorem principal {x : Parameters F} (h₃ : ‖(3:F)‖ < 1)
    (hp : ∀ k : ℕ, 0 < k →
      HasSum (fun i => ((kernel i).coeff (-(k:ℤ)) : F) * (index i).traceProduct x) 0) :
    PrincipalParts x 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact marked_remainder (k := 1) (by decide) h₃ (hp 2 (by decide))
  · exact marked_remainder (k := 2) (by decide) h₃ (hp 3 (by decide))
  · exact marked_remainder (k := 8) (by decide) h₃ (hp 9 (by decide))

theorem endpoint {x : Parameters F} (hx : x.Small) (h₃ : ‖(3:F)‖ < 1)
    (hp : ∀ k : ℕ, 0 < k →
      HasSum (fun i => ((kernel i).coeff (-(k:ℤ)) : F) * (index i).traceProduct x) 0) :
    x.α = 0 ∧ x.γ = 0 ∧ x.ξ * x.η = 0 :=
  (principal h₃ hp).vanish h₃ hx rfl rfl rfl

end Turns.Leading.TraceWord
