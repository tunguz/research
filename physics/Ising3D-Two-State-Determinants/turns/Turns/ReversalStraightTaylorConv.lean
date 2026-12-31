import Turns.ReversalStraightTaylor
import Turns.ReversalStraightTaylorPair

/-!
# Coefficient rigidity of the undivided norm

The finite Euler recurrence in thermal degree identifies all coefficients
of the Laurent norm with the independently constructed integral polynomial
rows. The convolution uses every decomposition of each parameter monomial.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Finset Infinity ReversalMixed
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]
    {Z : Exp → K[T;T⁻¹]} {G : ℕ → Vars K}

def EulerLaw (G : ℕ → Vars K) : Prop := ∀ n : ℕ, (n:K) • G n =
  6 * ∑ ij ∈ HasAntidiagonal.antidiagonal n, G ij.1 * poly ((2:K)⁻¹) ij.2

omit [CharZero K] in
theorem EulerLaw.eq (h : EulerLaw G) (n : ℕ) (d : Exp) :
    (n:K) * (G n).coeff (idx d) =
      6 * ∑ ij ∈ HasAntidiagonal.antidiagonal n, ∑ ab ∈ expPairs d,
        (G ij.1).coeff (idx ab.1) * (poly ((2:K)⁻¹) ij.2).coeff (idx ab.2) := by
  have he := h n
  rw [MvPolynomial.smul_eq_C_mul, ←map_ofNat (MvPolynomial.C (σ:=Fin 6) (R:=K)) 6] at he
  have hh := congrArg (fun p : Vars K => p.coeff (idx d)) he
  simpa only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum,idx_mul] using hh

theorem conv_rows (he : Conv 1 Z (F K)) (law : Raw.ScalarOver (Vars K))
    (n : ℕ) (d : Exp) :
    (n:K) * coeff n (Decay.expand (Z d)) =
      6 * ∑ ij ∈ HasAntidiagonal.antidiagonal n, ∑ ab ∈ expPairs d,
        coeff ij.1 (Decay.expand (Z ab.1)) *
          (poly ((2:K)⁻¹) ij.2).coeff (idx ab.2) := by
  have hp : ∀ f : K⟦X⟧, coeff n (X * derivative f) = (n:K) * coeff n f := by
    intro f
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
  rw [← hp]
  have hh := he.relation d
  rw [map_one,one_mul] at hh
  rw [hh,PowerSeries.coeff_ofNat_mul,map_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [coeff_mul,F_coeff _ law]

theorem norm_eq (h₀ : Z 0 = 1)
    (h₁ : ∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0)
    (he : Conv 1 Z (F K)) (law : Raw.ScalarOver (Vars K)) (hg : G 0 = 1)
    (hG : EulerLaw G) (n : ℕ) (d : Exp) :
    coeff n (Decay.expand (Z d)) = (G n).coeff (idx d) := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply,hg]
      by_cases hd : d = 0
      · simp [hd,h₀,idx_zero]
      · have hu : idx d ≠ 0 := fun h => hd (idx.injective (h.trans idx_zero.symm))
        rw [h₁ d hd]
        rw [MvPolynomial.coeff_one,ite_eq_right (Ne.symm hu)]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:K) ≠ 0)
    rw [conv_rows he law,hG.eq]
    apply congrArg ((6:K)*·)
    refine Finset.sum_congr rfl fun ij hij => Finset.sum_congr rfl fun ab _ => ?_
    by_cases h : ij.2 = 0
    · simp [h,poly]
    · have hs := HasAntidiagonal.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega)]

end Turns.Reversal.Straight.Taylor
