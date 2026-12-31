import Turns.ReversalMomentScale
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Uniform moment bounds from the leading implicit root

In a Gauss norm on the inactive coefficient algebra the projection is
contracting and each inactive D has norm at most one. We only require
the reduction of η₂ at x=q=J=0, and work with completely unrestricted
higher corrections in the open unit ball.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles IsUltrametricDist

variable {K R : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedCommRing R] [NormOneClass R] [NormedAlgebra K R] [IsUltrametricDist R]
    {p e b γ : K}

/-- z₀, z₁, z₂ are the coefficients of χ⁻²η₂(χτ).
D represents the sum of the inactive D₂ and D₃, with L = I₀. -/
structure RootBall (S : Scale p e b γ) (R : Type*) [NormedCommRing R] [NormOneClass R]
    [NormedAlgebra K R] [IsUltrametricDist R] where
  z : Root R
  D : R
  L : R →ₗ[K] K
  norm_D : ‖D‖ ≤ 1
  contract : ∀ a, ‖L a‖ ≤ ‖a‖
  one : L 1 = 1
  inactive : L D = 4
  degree₀ : ‖z.a₀ - (-((2*S.P+8*S.E : integers K) : K) • (1 : R) +
    (S.E : K) • D)‖ < 1
  degree₁ : ‖z.a₁‖ < 1
  degree₂ : ‖z.a₂‖ < 1

namespace RootBall
variable {S : Scale p e b γ} (a : RootBall S R)

def η : Root R := ⟨(S.χ^2) • a.z.a₀,S.χ • a.z.a₁,a.z.a₂⟩

omit [NormOneClass R] in
private theorem norm_sum {u v : R} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u + v‖ ≤ 1 := (norm_add_le_max _ _).trans (max_le hu hv)

omit [NormOneClass R] in
private theorem small_sum {u v : R} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖u + v‖ < 1 := (norm_add_le_max _ _).trans_lt (max_lt hu hv)

theorem initial :
    ‖a.L a.η.a₀ + S.χ^2 * ((2*S.P + 4*S.E : integers K) : K)‖ < ‖S.χ‖^2 := by
  have h := (a.contract _).trans_lt a.degree₀
  rw [map_sub,map_add,map_smul,map_smul,a.one,a.inactive] at h
  rw [η]
  simp only [map_smul,smul_eq_mul,← mul_add,norm_mul,norm_pow]
  apply mul_lt_of_lt_one_right (pow_pos S.pos _)
  simp only [smul_eq_mul,← ValuationSubring.subtype_apply,map_add,map_mul,map_ofNat] at h ⊢
  convert h using 2
  ring

theorem unit : ‖a.z.a₀‖ ≤ 1 := by
  have h := norm_sum a.degree₀.le (norm_sum
    (show ‖-((2*S.P+8*S.E : integers K) : K) • (1 : R)‖ ≤ 1 by
      rw [norm_smul,norm_neg,norm_one,mul_one]
      exact (2*S.P+8*S.E : integers K).property)
    (show ‖(S.E : K) • a.D‖ ≤ 1 by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) a.norm_D).trans S.E.property))
  rwa [sub_add_cancel] at h

theorem small (hp : residue S.P = 0) (he : residue S.E = 0) : ‖a.z.a₀‖ < 1 := by
  have h := small_sum a.degree₀ (small_sum
    (show ‖-((2*S.P+8*S.E : integers K) : K) • (1 : R)‖ < 1 by
      rw [norm_smul,norm_neg,norm_one,mul_one,← valnorm_lt]
      simp only [map_add,map_mul,hp,he,mul_zero,add_zero])
    (show ‖(S.E : K) • a.D‖ < 1 by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) a.norm_D).trans_lt ((valnorm_lt _).mp he)))
  rwa [sub_add_cancel] at h

theorem bound {μ d : ℝ} (hd : ‖a.z.a₀‖ ≤ d) (h₁ : ‖a.z.a₁‖ ≤ μ)
    (h₂ : ‖a.z.a₂‖ ≤ μ) : Bound a.η a.L.toAddMonoidHom ‖S.χ‖ μ d := by
  intro u v w
  refine (a.contract _).trans ?_
  have h₀' : ‖a.η.a₀‖ ≤ ‖S.χ‖^2*d := by
    simp only [η,norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  have h₁' : ‖a.η.a₁‖ ≤ ‖S.χ‖*μ := by
    simp only [η,norm_smul]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  have hμ := (norm_nonneg _).trans h₁
  have hd' := (norm_nonneg _).trans hd
  calc
    _ ≤ (‖a.η.a₀^u * a.η.a₁^v‖ * ‖a.η.a₂^w‖) := norm_mul_le _ _
    _ ≤ ((‖S.χ‖^2*d)^u * (‖S.χ‖*μ)^v) * μ^w := by
      gcongr
      · refine (norm_mul_le _ _).trans ?_
        gcongr
        · exact (_root_.norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h₀' _)
        · exact (_root_.norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h₁' _)
      · exact (_root_.norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h₂ _)
    _ = _ := by rw [pow_add,pow_mul,pow_add,mul_pow,mul_pow]; ring

theorem primary :
    ∃ μ, 0 ≤ μ ∧ μ < 1 ∧ Bound a.η a.L.toAddMonoidHom ‖S.χ‖ μ 1 :=
  ⟨max ‖a.z.a₁‖ ‖a.z.a₂‖, (norm_nonneg _).trans (le_max_left _ _),
   max_lt a.degree₁ a.degree₂, a.bound a.unit (le_max_left _ _) (le_max_right _ _)⟩

theorem improved (hp : residue S.P = 0) (he : residue S.E = 0) :
    ∃ μ, 0 ≤ μ ∧ μ < 1 ∧ Bound a.η a.L.toAddMonoidHom ‖S.χ‖ μ μ :=
  ⟨max ‖a.z.a₀‖ (max ‖a.z.a₁‖ ‖a.z.a₂‖), (norm_nonneg _).trans (le_max_left _ _),
   max_lt (a.small hp he) (max_lt a.degree₁ a.degree₂),
   a.bound (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

end RootBall
end Turns.ReversalMoment
