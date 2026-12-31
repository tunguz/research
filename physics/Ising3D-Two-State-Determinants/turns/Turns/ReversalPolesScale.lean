import Turns.ReversalPolesRows
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Weighted scaling and reduction for the eight reversal coordinates

Taking one root for each coordinate and maximizing the resulting norms
constructs a scale inside the given field. The residue map lands in the
algebraic closure to accommodate subsequent changes of weighted chart.
-/
noncomputable section
namespace Turns.Reversal.Poles
open IsUltrametricDist

variable {K : Type*} [NormedField K]

private theorem weight_pos (i : Fin 8) : 0 < weight i := by
  unfold weight
  split <;> decide

theorem exists_scale [IsAlgClosed K] (p : Pt K) :
    ∃ s : K, s ≠ 0 ∧ (∀ i, ‖s ^ weight i * p i‖ ≤ 1) ∧
      (s = 1 ∨ (‖s‖ < 1 ∧ ∃ i, ‖s ^ weight i * p i‖ = 1)) := by
  choose q hq using fun i => IsAlgClosed.exists_pow_nat_eq (p i) (weight_pos i)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖q i‖)
    (Finset.univ_nonempty (α := Fin 8))
  have hmax (i : Fin 8) : ‖q i‖ ≤ ‖q j‖ := hj i (Finset.mem_univ i)
  rcases le_or_gt ‖q j‖ 1 with h | h
  · refine ⟨1, one_ne_zero, fun i => ?_, .inl rfl⟩
    rw [one_pow, one_mul, ← hq, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((hmax i).trans h)
  have hp := zero_lt_one.trans h
  have hn := norm_pos_iff.mp hp
  refine ⟨(q j)⁻¹, inv_ne_zero hn, fun i => ?_, .inr ⟨?_,j,?_⟩⟩
  · rw [← hq, ← mul_pow, norm_pow, norm_mul, norm_inv, inv_mul_eq_div]
    exact pow_le_one₀ (div_nonneg (norm_nonneg _) hp.le) ((div_le_one hp).mpr (hmax i))
  · rwa [norm_inv, inv_lt_one₀ hp]
  · rw [← hq, ← mul_pow, inv_mul_cancel₀ hn, one_pow, norm_one]

variable [IsUltrametricDist K]

def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0 : K)‖ ≤ 1 by simp
  one_mem' := show ‖(1 : K)‖ ≤ 1 by simp
  add_mem' := fun {x y} hx hy => (norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => show ‖-x‖ ≤ 1 by rwa [norm_neg]
  mul_mem' := fun {x y} hx hy => show ‖x * y‖ ≤ 1 by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  mem_or_inv_mem' := fun x => by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_or_gt ‖x‖ 1).imp_right fun h => (inv_lt_one₀ (zero_lt_one.trans h)).mpr h |>.le

abbrev ClosedResidue (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  AlgebraicClosure (IsLocalRing.ResidueField (integers K))

def residue : integers K →+* ClosedResidue K :=
  (algebraMap (IsLocalRing.ResidueField (integers K)) (ClosedResidue K)).comp
    (IsLocalRing.residue (integers K))

theorem unit_iff_norm_one (r : integers K) : IsUnit r ↔ ‖(r : K)‖ = 1 := by
  constructor
  · intro hr
    obtain ⟨s,hs⟩ := hr.exists_right_inv
    have he : (r : K) * (s : K) = 1 := congrArg (fun x : integers K => (x : K)) hs
    apply le_antisymm r.property
    calc
      1 = ‖(r : K) * (s : K)‖ := by rw [he,norm_one]
      _ ≤ ‖(r : K)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) s.property
  · intro h
    have hn : (r : K) ≠ 0 := norm_pos_iff.mp (by rw [h]; exact zero_lt_one)
    let s : integers K := ⟨(r : K)⁻¹, show ‖(r : K)⁻¹‖ ≤ 1 by simp [h]⟩
    exact isUnit_iff_exists_inv.mpr ⟨s, Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem valnorm_lt (r : integers K) : residue r = 0 ↔ ‖(r : K)‖ < 1 := by
  rw [residue, RingHom.comp_apply, map_eq_zero_iff
    (algebraMap (IsLocalRing.ResidueField (integers K)) (ClosedResidue K))
    (algebraMap (IsLocalRing.ResidueField (integers K)) (ClosedResidue K)).injective]
  have hr : ‖(r : K)‖ ≤ 1 := r.property
  exact (not_iff_not.mp (by
    rw [not_lt]
    change (IsLocalRing.residue (integers K) r ≠ 0) ↔ _
    rw [IsLocalRing.residue_ne_zero_iff_isUnit, unit_iff_norm_one]
    exact ⟨fun h => h.ge, le_antisymm hr⟩))

theorem residue_char (h₃ : ‖(3 : K)‖ < 1) : CharP (ClosedResidue K) 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  rw [← map_natCast (residue (K := K)), valnorm_lt]
  rw [← ValuationSubring.subtype_apply, map_natCast]
  simpa using h₃

end Turns.Reversal.Poles
