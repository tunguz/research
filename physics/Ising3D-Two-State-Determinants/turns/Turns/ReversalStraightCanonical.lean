import Turns.ReversalStraightTransfer
import Turns.ReversalStraightChartRows

/-! # Canonical divided derivative rows at the infinity face -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ}

abbrev Input (x : Point K) (P : Exp → ℕ → K) (c : ℚ) (y : K) :=
  Expansion x P (((c : K)/2)/2) y

variable (a : Input x P c y) (hy : ‖y‖ < 1) (hg : Growth a.F)

def firstProjection : Projection x P where
  w := ((c : K)/2)/2
  s := y
  strict := hy
  F := a.F
  integral := a.integral
  summed := a.summed
  derivative := a.derivative

include hy hg in
theorem radiusEstimate (hx : Small x) (h₃ : ‖(3:K)‖ < 1) : RadiusEstimate x y (c:K) := by
  intro n _
  have hh := high_le (firstProjection a hy) hx hg n
  change ‖target (((c:K)/2)/2) y n‖ ≤ _ at hh
  have he : target (((c:K)/2)/2) y n = -((c:K)*Pressure.z (2*n)*y^n)/2 := by
    rw [target]; ring
  rwa [he,norm_div,norm_neg,Leading.norm_two h₃,div_one] at hh

def twice (n : ℕ) (d : Exp) := 2 * high a.F n d

omit [CharZero K] in
include hy hg in
theorem twice_supported (n : ℕ) : Supported n (twice a n) := by
  intro d hd
  have hh : high a.F n d ≠ 0 := fun h => hd (by rw [twice,h,mul_zero])
  obtain ⟨hm,hi⟩ := high_supported (firstProjection a hy) hg n d hh
  refine ⟨hm, ?_⟩
  rw [twice,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans
    (by simpa using IsUltrametricDist.norm_natCast_le_one K 2)

variable (p : LiftParams x y)
include hy in
theorem twice_sum (hx : Small x) (n : ℕ) :
    HasSum (scaled x p.χ n (twice a n)) (-(c:K)*Pressure.z (2*n)*(p.g:K)^(2*n)) := by
  have h := ((high_sum (firstProjection a hy) hx n).mul_left (2:K)).div_const (p.χ ^ n)
  change HasSum _ (2 * target (((c:K)/2)/2) y n / p.χ^n) at h
  rw [show 2 * target (((c:K)/2)/2) y n / p.χ^n =
      -(c:K)*Pressure.z (2*n)*(p.g:K)^(2*n) by
        rw [pow_mul,p.ratio,div_pow,target]; ring] at h
  apply h.congr_fun
  intro d
  change _ = 2*(mono x d * high a.F n d) / p.χ^n
  rw [scaled,twice,mul_left_comm (mono x d)]

def pLift (h₃ : ‖(3:K)‖ < 1) : integers K :=
  ⟨(p.D:K)/2, by
    change ‖(p.D:K)/2‖ ≤ 1
    rw [norm_div,Leading.norm_two h₃,div_one]
    exact p.D.property⟩

def front (n : ℕ) (d : Exp) (h : Supported n (twice a n)) : integers K :=
  ⟨twice a n d, by
    change ‖twice a n d‖ ≤ 1
    by_cases hd : twice a n d = 0
    · simp [hd]
    exact (h d hd).2⟩

def row (h₃ : ‖(3:K)‖ < 1) (n : ℕ) : Polynomial (integers K) :=
  ∑ d ∈ top n, Polynomial.C (front a n d (twice_supported a hy hg n) *
    pLift p h₃ ^ d 0 * p.C ^ d 2 * p.R ^ d 5) * Polynomial.X ^ d 1

theorem row_top (h₃ : ‖(3:K)‖ < 1) (n : ℕ) :
    ∑ d ∈ top n, scaled x p.χ n (twice a n) d =
      (integers K).subtype ((row a hy hg p h₃ n).eval p.E) := by
  rw [row,Polynomial.eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨hm,ha⟩ := mem_top.mp hd
  obtain ⟨h3,h4⟩ := Nat.add_eq_zero_iff.mp ha
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    map_mul,map_pow]
  change _ = twice a n d * ((p.D:K)/2)^(d 0) * (p.C:K)^(d 2) * (p.R:K)^(d 5) * (p.E:K)^(d 1)
  have h0 : (p.D:K)/2 = x 0 / p.χ := by rw [p.straight]; ring
  have hv : mono x d = x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 * x 5 ^ d 5 := by
    simp [mono, Fin.prod_univ_succ,h3,h4,mul_assoc]
  rw [scaled,hv,h0,p.mixed,p.rho,p.energy]
  rw [show p.χ^n = p.χ^(d 0+d 1+d 2+d 5) from congrArg (p.χ ^ ·) hm.symm]
  simp only [pow_add,div_eq_mul_inv,mul_inv]
  ring

theorem row_is_canonical (h₃ : ‖(3:K)‖ < 1) (hx : Small x) (n : ℕ) :
    Row x p.χ n (-(c:K)*Pressure.z (2*n)*(p.g:K)^(2*n))
      ((integers K).subtype ((row a hy hg p h₃ n).eval p.E)) :=
  ⟨twice a n,twice_supported a hy hg n,twice_sum a hy p hx n,row_top a hy hg p h₃ n⟩

end Turns.Reversal.Straight.Infinity

