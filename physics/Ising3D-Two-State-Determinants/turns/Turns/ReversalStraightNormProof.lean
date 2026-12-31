import Turns.ReversalStraightNormEval
import Turns.ReversalStraightConv
import Turns.ReversalStraightBinomial
import Turns.ReversalProjectionFormalNorm

/-!
# The norm at the first straight boundary from the formal Euler equations

The forward transfer needs an integral Laurent solution of the coefficient
recursion, with its constant rows fixed. Its growth, summed value, decay,
upper face and compatibility with the pressure in every order follow here.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open PowerSeries Poles
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {Q : ℚ} {x : RepeatScaled Q K} {v : Point K} {P : Exp → ℕ → K} {y : K}
    {a : Input v P Q y} {hy : ‖y‖ < 1} {hg : Growth a.F}
    {p : LiftParams v y} {h₃ : ‖(3:K)‖ < 1}

/-- Integrality of the formal Euler solution. -/
def NormLaw (F : Exp → K[T;T⁻¹]) :=
  ∀ Z : Exp → K[T;T⁻¹], Z 0 = 1 → (∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0) →
    Conv 1 Z F → Integral Z

/-- Principal homogeneous term of the projected derivative, in characteristic zero. -/
def SignedRows (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1) :=
  ∀ r : integers K, r^2 = p.R →
    6 * bonds (pLift p h₃) p.C p.R (numerator a hy hg) =
    Boundary.signed (Polynomial.C r) (Polynomial.C p.D) Polynomial.X (Polynomial.C p.C)

variable [IsAlgClosed K] [CompleteSpace K]

theorem SignedRows.top (h : SignedRows a hy hg p h₃)
    (h0 : a.F 0 = 0)
    (hl : ∀ d, ∃ L : K[T;T⁻¹], X * derivative (Decay.expand L) = 6 * Decay.expand (a.F d) ∧
      constantCoeff (Decay.expand L) = 0)
    (hI : NormLaw a.F) (hv : Small v) (hr : v 5 ≠ 0) (hc : Q ≠ 0) :
    Nonempty (TopIdentity x a hy hg p h₃) := by
  obtain ⟨Z,hZ,h1,hcZ⟩ := exists_formal_norm h0 hl
  have hZ' := hI Z hZ h1 hcZ
  have hsum := hZ'.actual x p a hZ h1 hcZ hv hr
  have hb := radiusEstimate a hy hg hv h₃
  have hnorm := hZ'.normCoeffs x p hv hr hsum (actual_decay x hv hr p h₃ hb hc)
  have he := hZ'.law a hy hg (fun n d hd => by simpa only [one_mul] using hcZ.high hg n d hd)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (p.R:K) (show 0 < 2 by decide)
  have ht' : ‖t‖ ≤ 1 := by
    by_contra! hu
    have hbounded : ‖(p.R:K)‖ ≤ 1 := p.R.property
    rw [← ht,norm_pow] at hbounded
    exact (not_lt_of_ge hbounded) (one_lt_pow₀ hu (by decide))
  let r : integers K := ⟨t,ht'⟩
  have hroot : r^2 = p.R := Subtype.ext ht
  let z : BasicTop x a hy hg p h₃ :=
    ⟨r,hroot,hZ'.rows,hZ'.band (hcZ.growth hg),hnorm,hZ'.one hZ,he,h r hroot⟩
  exact ⟨z.top x a hy hg p h₃ hv hr⟩

end Turns.Reversal.Straight.Infinity
