import Turns.ReversalStraightChart

/-! # The boundary-series comparison from coefficient identities

The denominator of the rational multiplier is cleared once, uniformly
in all orders. The lifted divided rows are obtained from the same norm
bound that gives the scale inequality.
-/

noncomputable section
namespace Turns.Reversal.Straight
open PowerSeries Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {x : Point K} {y : K} {c : ℚ}

def ghostSeries (S : PowerSeries (integers K)) :=
  X * derivative S * invOfUnit S 1

omit [CharZero K] in
theorem ghostSeries_eq {S : PowerSeries (integers K)} (hS : constantCoeff S = 1) :
    ghostSeries S * S = X * derivative S := by
  rw [ghostSeries,mul_assoc,invOfUnit_mul _ _ hS,mul_one]

theorem comparison_of_ghost {g : integers K} {V : PowerSeries (integers K)}
    (hc : c ≠ 0) (hv : ∀ n, (integers K).subtype (coeff n V) =
        -(6 * (c:K) * (Pressure.z n:K) * (g:K)^n)) :
    ∃ a b, a.Coprime b ∧ a ≠ 0 ∧ b ≠ 0 ∧ Boundary.Comparison g V a b := by
  let q := -c / 2
  have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  have he : (q.den : K) * (-(c : K) / 2) = (q.num : K) := by
    have h : (q.den : K) * (q : K) = (q.num : K) := by
      exact_mod_cast q.den_mul_eq_num
    simpa only [q, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using h

  have hh (n : ℕ) : (q.num : integers K) * coeff n (Euler.scaledV g) =
      (q.den : integers K) * coeff n V := by
    apply (integers K).subtype_injective
    rw [Euler.scaledV, coeff_rescale, coeff_map, coeff_mk, Int.coe_castRingHom, map_mul, map_intCast,
      map_mul, map_pow, map_intCast, map_mul, map_natCast, hv, Pressure.V, Int.cast_mul,
      Int.cast_ofNat, ← he, ValuationSubring.subtype_apply]
    ring
  refine ⟨q.num.natAbs,q.den,q.reduced,Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq),
    q.den_ne_zero,?_⟩
  rcases q.num.natAbs_eq with hp|hn
  · left
    ext n
    rw [coeff_natCast_mul, coeff_natCast_mul, ← hh,
      show (q.num : integers K) = q.num.natAbs from by
        simpa only [Int.cast_natCast] using congrArg (Int.cast (R := integers K)) hp]
  · right
    ext n
    rw [map_add, coeff_natCast_mul, coeff_natCast_mul, ← hh,
      show (q.num : integers K) = -(q.num.natAbs : integers K) from by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := integers K)) hn,
      neg_mul, add_neg_cancel, map_zero]


omit [CharZero K] in
theorem LiftParams.divided_integral (p : LiftParams x y)
    (hv : x 5 ≠ 0) (hb : RadiusEstimate x y (c:K)) (n : ℕ) (hn : 2 ≤ n) :
    -(c:K) * (Pressure.z (2*n):K) * (p.g : K)^(2*n) ∈ integers K := by
  change ‖-(c:K) * (Pressure.z (2*n):K) * (p.g : K)^(2*n)‖ ≤ 1
  have hpos : 0 < ‖p.χ‖ := p.size.symm ▸ base_pos hv
  rw [neg_mul,neg_mul,norm_neg,pow_mul,p.ratio,div_pow,← mul_div_assoc,norm_div,norm_pow,
    div_le_one (pow_pos hpos _),p.size]
  exact hb n hn


/-- Only the coefficients of the integral norm and its top polynomial
remain. Neither a denominator, a sign nor a lifted divided row is supplied. -/
structure RawLiftRows (p : LiftParams x y) (c : ℚ) where
  S : (integers K)⟦X⟧
  unit : constantCoeff S = 1
  ghost : ∀ n, (integers K).subtype (coeff n (ghostSeries S)) =
    -(6 * (c:K) * (Pressure.z n:K) * (p.g:K)^n)
  rowPoly : ℕ → Polynomial (integers K)
  at_infinity : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    Infinity.Row x p.χ n (-(c:K) * (Pressure.z (2*n):K) * (p.g:K)^(2*n))
      ((integers K).subtype ((rowPoly n).eval p.E))
  rows : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    6 * (rowPoly n).eval p.D = Boundary.sixDerivative p.R p.D p.C n
  product : Boundary.LimitNorm p.r (residue p.D) (residue p.C) (PowerSeries.map residue S)

theorem RawLiftRows.lift {p : LiftParams x y} (h : RawLiftRows p c) (hc : c ≠ 0)
    (hv : x 5 ≠ 0) (hb : RadiusEstimate x y (c:K)) :
    Nonempty (Lift x y (integers K) (ClosedResidue K)) := by
  let δ (n : ℕ) : integers K := if hn : 2 ≤ n then
    ⟨_,p.divided_integral hv hb n hn⟩ else 0
  have he (n : ℕ) (hn : 2 ≤ n) : (integers K).subtype (δ n) =
      -(c:K) * (Pressure.z (2*n):K) * (p.g:K)^(2*n) := by
    simp only [δ,dite_eq_left hn]
    rfl

  obtain ⟨a,b,hpr,ha,hb,hcomp⟩ := comparison_of_ghost hc h.ghost
  refine ⟨p.lift ⟨ghostSeries h.S,h.S,a,b,hpr,ha,hb,hcomp,h.unit,ghostSeries_eq h.unit,
    δ,h.rowPoly,?_,?_,h.rows,h.product⟩⟩
  · intro n hn _
    apply (integers K).subtype_injective
    rw [h.ghost,map_mul,map_ofNat,he n hn]
    ring
  · intro n hn hu
    rw [he n hn]
    exact h.at_infinity n hn hu

theorem lift_of_rows [IsAlgClosed K] (h₃ : ‖(3:K)‖ < 1) (hc : c ≠ 0)
    (hv : x 5 ≠ 0) (hb : RadiusEstimate x y (c:K))
    (rows : ∀ p : LiftParams x y, Nonempty (RawLiftRows p c)) :
    Nonempty (Lift x y (integers K) (ClosedResidue K)) := by
  have hc' : (c:K) ≠ 0 := by exact_mod_cast hc
  obtain ⟨p⟩ := liftParams h₃ hv (hb.le h₃ hc' hv)
  obtain ⟨r⟩ := rows p
  exact r.lift hc hv hb

end Turns.Reversal.Straight
