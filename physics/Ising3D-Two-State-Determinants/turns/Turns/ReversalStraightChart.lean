import Turns.ReversalStraightBridge
import Turns.ReversalStraightLimitScale

/-!
# Canonical valuation lifts for the limiting straight scale

The scale is chosen from an actual coordinate. When its radius agrees
with that of the target, the target itself may be taken as the generator.
This removes any ambiguity of a square-root sign at a unit ratio.
-/
noncomputable section
namespace Turns.Reversal.Straight
open PowerSeries First Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {x : Point K} {y : K}

structure LiftParams (x : Point K) (y : K) where
  χ : K
  size : ‖χ‖ = base x
  R : integers K
  D : integers K
  E : integers K
  C : integers K
  g : integers K
  r : ClosedResidue K
  root : r^2 = residue R
  rho : (R:K) = x 5 / χ
  straight : (D:K) = 2*x 0 / χ
  energy : (E:K) = x 1 / χ
  mixed : (C:K) = x 2 / χ
  ratio : (g:K)^2 = y / χ
  normalized : ‖y / χ‖ = 1 → g = 1


structure LiftRows (p : LiftParams x y) where
  V : (integers K)⟦X⟧
  S : (integers K)⟦X⟧
  a : ℕ
  b : ℕ
  prime : a.Coprime b
  numerator : a ≠ 0
  denominator : b ≠ 0
  series : Boundary.Comparison p.g V a b
  unit : constantCoeff S = 1
  derivative : V * S = X * PowerSeries.derivative S
  δ : ℕ → integers K
  rowPoly : ℕ → Polynomial (integers K)
  divided : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n
  at_infinity : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    Infinity.Row x p.χ n (integers K |>.subtype (δ n))
      (integers K |>.subtype ((rowPoly n).eval p.E))
  rows : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    6 * (rowPoly n).eval p.D = Boundary.sixDerivative p.R p.D p.C n
  product : Boundary.LimitNorm p.r (residue p.D) (residue p.C) (PowerSeries.map residue S)

def LiftParams.lift (p : LiftParams x y) (h : LiftRows p) :
    Lift x y (integers K) (ClosedResidue K) :=
  ⟨(integers K).subtype,residue,(fun a => a.property),valnorm_lt,
    p.χ,p.size,p.R,p.D,p.E,p.C,p.g,p.r,p.root,p.rho,p.straight,p.energy,p.mixed,
    p.ratio,p.normalized,h.V,h.S,h.a,h.b,h.prime,h.numerator,h.denominator,h.series,
    h.unit,h.derivative,h.δ,h.rowPoly,h.divided,h.at_infinity,h.rows,h.product⟩


/- The actual radius is realized by one of p,E,ℓ′,ρ. -/
omit [IsUltrametricDist K] in
theorem base_exists (v : Point K) : ∃ t : K, ‖t‖ = base v := by
  unfold base
  rw [max_def,max_def,max_def]
  split <;> split <;> split <;> exact ⟨_,rfl⟩

omit [IsUltrametricDist K] in
theorem base_pos (hv : x 5 ≠ 0) : 0 < base x :=
  (norm_pos_iff.mpr hv).trans_le ((le_max_right _ _).trans (le_max_right _ _))

def RadiusEstimate (x : Point K) (y Q : K) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ‖Q * (Pressure.z (2*n) : K) * y ^ n‖ ≤ base x ^ n

theorem RadiusEstimate.le {Q : K} (h₃ : ‖(3:K)‖ < 1) (hQ : Q ≠ 0)
    (hv : x 5 ≠ 0) (h : RadiusEstimate x y Q) : ‖y‖ ≤ base x := by
  obtain ⟨t,ht⟩ := base_exists x
  have hpos : 0 < ‖t‖ := ht.symm ▸ base_pos hv
  rw [← ht,← div_le_one hpos,← norm_div]
  apply scale_le h₃ hQ
  intro n hn
  rw [div_pow,← mul_div_assoc,norm_div,norm_pow,div_le_one (pow_pos hpos _),ht]
  exact h n hn

variable [IsAlgClosed K]

private theorem unit_square {t : K} (h : ‖t‖ ≤ 1) (ht : ‖t‖ = 1 → t = 1) :
    ∃ a : integers K, (a:K)^2 = t ∧ (‖t‖ = 1 → a = 1) := by
  rcases h.eq_or_lt with h|h
  · exact ⟨1,by rw [ht h]; exact one_pow _,fun _ => rfl⟩
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < 2 by decide)
  have hv' : ‖v‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg v)
    (show (2 : ℕ) ≠ 0 by decide)).mp (by rwa [← norm_pow,hv])
  exact ⟨⟨v,hv'.le⟩,hv,fun ht => (h.ne ht).elim⟩


theorem liftParams (h₃ : ‖(3:K)‖ < 1) (hv : x 5 ≠ 0) (hy : ‖y‖ ≤ base x) :
    Nonempty (LiftParams x y) := by
  have hpos := base_pos hv
  obtain ⟨χ,hχ,hχ'⟩ : ∃ t : K, ‖t‖ = base x ∧ (‖y‖ = base x → t = y) := by
    rcases hy.eq_or_lt with h|h
    · exact ⟨y,h,fun _ => rfl⟩
    obtain ⟨t,ht⟩ := base_exists x
    exact ⟨t,ht,fun he => (h.ne he).elim⟩
  have hs : 0 < ‖χ‖ := hχ.symm ▸ hpos
  have div (v : K) (h : ‖v‖ ≤ base x) : v/χ ∈ integers K := by
    change ‖v/χ‖ ≤ 1
    rwa [norm_div,div_le_one hs,hχ]
  let R : integers K := ⟨_,div (x 5) ((le_max_right _ _).trans (le_max_right _ _))⟩
  let D : integers K := ⟨_,div (2*x 0) (by
    rw [norm_mul,Leading.norm_two h₃,one_mul]
    exact (le_max_left _ _).trans (le_max_left _ _))⟩
  let E : integers K := ⟨_,div (x 1) ((le_max_right _ _).trans (le_max_left _ _))⟩
  let C : integers K := ⟨_,div (x 2) ((le_max_left _ _).trans (le_max_right _ _))⟩

  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (residue R) (show 0 < 2 by decide)
  obtain ⟨g,hg,hg'⟩ := unit_square (t := y/χ) (div y hy) (by
    intro he
    rw [norm_div,div_eq_iff hs.ne',one_mul,hχ] at he
    rw [← hχ' he,div_self (norm_pos_iff.mp hs)])
  exact ⟨⟨χ,hχ,R,D,E,C,g,r,hr,rfl,rfl,rfl,rfl,hg,hg'⟩⟩

end Turns.Reversal.Straight
