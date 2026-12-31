import Turns.ReversalStraightScale
import Turns.ReversalStraightInfinity
import Turns.ReversalStraightPattern
import Turns.ReversalStraightLimitDet

/-!
# Joining the two straight scales

The main result here is conditional on identities for the expansion of
the determinant. The three groups of inputs are separated so that the
remaining coefficient calculations can be verified individually.

* First.Pattern specifies the support and faces of A₁, A₂ at Y = 1.
* Lift records a lifted power-series identity, five divided rows at the
  limiting scale, and the product expression for the reduced norm.
* The Laurent-polynomial data give the new-scale divided derivative.
  FourSlices specifies its support bounds and four initial forms.

No residue vanishing, strict scale inequality or vanishing of principal
parts on the new scale is assumed.
-/

noncomputable section
namespace Turns.Reversal.Straight

open PowerSeries First
open scoped LaurentPolynomial

variable {K A κ : Type*} [NormedField K] [CommRing A] [Field κ]
  {x : Point K} {y : K}

/-- The ratio y/χ is lifted as a square because the norm series is written
in the original bond variable. If the two radii agree, choose χ = y and
take the positive sign for the lift of one. -/
structure Lift (x : Point K) (y : K) (A κ : Type*) [CommRing A] [Field κ] where
  ι : A →+* K
  φ : A →+* κ
  integral : ∀ t, ‖ι t‖ ≤ 1
  reduction : ∀ t, φ t = 0 ↔ ‖ι t‖ < 1
  χ : K
  size : ‖χ‖ = base x
  R : A
  D : A
  E : A
  C : A
  g : A
  r : κ
  root : r^2 = φ R
  rho : ι R = x 5 / χ
  straight : ι D = 2*x 0 / χ
  energy : ι E = x 1 / χ
  mixed : ι C = x 2 / χ
  ratio : ι g ^ 2 = y / χ
  normalized : ‖y / χ‖ = 1 → g = 1
  V : A⟦X⟧
  S : A⟦X⟧
  a : ℕ
  b : ℕ
  prime : a.Coprime b
  numerator : a ≠ 0
  denominator : b ≠ 0
  series : Boundary.Comparison g V a b
  unit : constantCoeff S = 1
  derivative : V * S = X * PowerSeries.derivative S
  δ : ℕ → A
  /-- Top polynomial *after* division in characteristic zero. It is evaluated
  first on the actual lift E, then on D only in the closed-form computation. -/
  rowPoly : ℕ → Polynomial A
  divided : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n
  at_infinity : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    Infinity.Row x χ n (ι (δ n)) (ι ((rowPoly n).eval E))
  rows : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → 6 * (rowPoly n).eval D = Boundary.sixDerivative R D C n
  product : Boundary.LimitNorm r (φ D) (φ C) (PowerSeries.map φ S)

variable [IsUltrametricDist K] [IsDomain A] [CharZero A] [CharP κ 3]

/-- The lifted comparison implies both the strictness at the new scale
and decay of its target. -/
theorem Lift.strict (l : Lift x y A κ) (h₃ : ‖(3 : K)‖ < 1) (hx : Small x)
    (hr : x 5 ≠ 0) (he : Estimates x) : Strict x ∧ ‖y/x 5‖ < 1 := by
  have hb : 0 < ‖l.χ‖ := by
    rw [l.size]
    exact (norm_pos_iff.mpr hr).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have vanishes {z : A} {c : K} (hz : l.ι z = c / l.χ) :
      l.φ z = 0 ↔ ‖c‖ < base x := by
    rw [l.reduction, hz, norm_div, div_lt_one hb, l.size]
  have hR := vanishes l.rho
  have hD := vanishes l.straight
  rw [norm_mul, Leading.norm_two h₃, one_mul] at hD
  have hE := vanishes l.energy
  have hC := vanishes l.mixed
  have hde : l.φ l.E = l.φ l.D := by
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub, l.reduction, map_sub, l.straight, l.energy,
      ← sub_div, norm_div, div_lt_one hb, l.size]
    exact he.relation h₃ hx hr
  have hn : l.φ l.R ≠ 0 ∨ l.φ l.D ≠ 0 ∨ l.φ l.E ≠ 0 ∨ l.φ l.C ≠ 0 := by
    by_contra! h
    exact (lt_irrefl (base x)) (max_lt (max_lt (hD.mp h.2.1) (hE.mp h.2.2.1))
      (max_lt (hC.mp h.2.2.2) (hR.mp h.1)))
  have hg : l.φ l.g = 0 ∨ l.g = 1 := by
    by_cases hg : l.φ l.g = 0
    · exact .inl hg
    have hi := l.integral l.g
    exact .inr (l.normalized (by
      rw [← l.ratio, norm_pow, hi.antisymm (le_of_not_gt (mt (l.reduction _).mpr hg)), one_pow]))
  have hcongr (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 6) :
      l.φ ((l.rowPoly n).eval l.D) = l.φ (l.δ n) := by
    rw [← Polynomial.eval₂_at_apply, ← hde, Polynomial.eval₂_at_apply]
    rw [eq_comm, ← sub_eq_zero, ← map_sub, l.reduction, map_sub]
    exact (l.at_infinity n hl hu).congr (norm_pos_iff.mp hb) l.size hx
  obtain ⟨hg,hd,he,hc,hr⟩ := Boundary.strict_from_norm (δ' := fun n => (l.rowPoly n).eval l.D)
    l.φ hde l.root hn l.series
    l.numerator l.denominator l.prime hg l.unit l.derivative l.divided hcongr l.rows l.product
  have hmax := le_of_not_gt (mt hR.mpr hr)
  refine ⟨⟨(hD.mp hd).trans_le hmax, (hE.mp he).trans_le hmax, (hC.mp hc).trans_le hmax⟩, ?_⟩
  have hy : ‖y / l.χ‖ < 1 := by
    rw [← l.ratio, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ((l.reduction _).mp hg) (by decide)
  rw [norm_div, div_lt_one hb, l.size] at hy
  rw [norm_div, div_lt_one (hb.trans_le (l.size.le.trans hmax))]
  exact hy.trans_le hmax

/-- The remaining straight case closes from the indicated expansion data.
The premise hne is exactly the earlier zero case. -/
theorem no_straight [CharZero K] {P : Exp → ℕ → K}
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x) (hr : x 5 ≠ 0)
    (hne : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 4 = 0)) (he : Estimates x)
    (l : Lift x y A κ) (w : K) (F : Exp → K[T;T⁻¹])
    (integral : ∀ d n, ‖PowerSeries.coeff n (Decay.expand (F d))‖ ≤ 1)
    (summed : ∀ n, HasSum
      (fun d => mono (nextScale x) d * PowerSeries.coeff n (Decay.expand (F d)))
      (target w (y / x 5) n))
    (derivative : ∀ d k, (F d).coeff (-(↑(k+1 : ℕ) : ℤ)) = pole P d k - pole P d (k+1))
    (g : FourSlices (nextScale x) P) : False := by
  obtain ⟨hs,hy⟩ := l.strict h₃ hx hr he
  exact hne (zero_case h₃ hx hs he ⟨w,y/x 5,hy,F,integral,summed,derivative⟩ g)

/-- Input to the projection argument at either scale, before the radius has
been shown to be strictly less than one. -/
structure Expansion (x : Point K) (P : Exp → ℕ → K) (w s : K) where
  F : Exp → K[T;T⁻¹]
  integral : ∀ d n, ‖PowerSeries.coeff n (Decay.expand (F d))‖ ≤ 1
  summed : ∀ n, HasSum (fun d => mono x d * PowerSeries.coeff n (Decay.expand (F d)))
    (target w s n)
  derivative : ∀ d k, (F d).coeff (-(↑(k+1 : ℕ) : ℤ)) = pole P d k - pole P d (k+1)

/-- With first and second scale expansions as input, vanishing at both
poles is a conclusion of coefficient decay. No bounds on the logarithmic
coefficients, on the order of poles or on the summability of principal
parts are part of the input. -/
theorem no_straight_of_coefficients [CharZero K] {P Q : Exp → ℕ → K} {w : K}
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x) (hr : x 5 ≠ 0) (hy : ‖y‖ < 1)
    (hne : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 4 = 0))
    (f : Expansion x Q (w / 2) y) (g : Pattern Q)
    (l : Lift x y A κ) (t : Expansion (nextScale x) P w (y / x 5))
    (s : FourSlices (nextScale x) P) : False := by
  have he := g.estimates ⟨w/2,y,hy,f.F,f.integral,f.summed,f.derivative⟩ hx h₃
  exact no_straight h₃ hx hr hne he l w t.F t.integral t.summed t.derivative s

end Turns.Reversal.Straight
