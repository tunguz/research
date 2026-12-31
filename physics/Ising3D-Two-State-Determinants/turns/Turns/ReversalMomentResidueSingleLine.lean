import Turns.ReversalMomentResidueSingleSymbol
import Turns.ReversalMomentExactSingleLog

/-!
# The one-axis face as a line with polynomial Y

The polynomial variable records the exponent of D₁⁻¹. The two formal
series variables inside and outside that variable track parameter weight
and total marker degree respectively.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone.SingleFace
open PowerSeries LastPole.Tensor
open scoped Polynomial

variable {R B : Type*} [CommRing R] [CommRing B]

private theorem embed_C (a : B) :
    Single.embed B (C a) = C (C (Polynomial.C a)) := by
  rw [Single.embed,map_C,RingHom.comp_apply]

private theorem embed_marker (ι : R →+* B) (d₂ d₃ : B) (x : R) :
    Single.embed B (marker ι x) = (polynomial ι d₂ d₃).center x := by
  rw [marker,map_mul,embed_C,Single.embed,map_X]
  rfl

theorem polynomial_symbol (ι : R →+* B) (d₂ d₃ : B) (x j q p e g b : R) :
    (polynomial ι d₂ d₃).mark (symbol x j q p e g b) =
      Single.line
        (E (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃))
        (A₀ (marker ι x) (marker ι j) (marker ι q) (marker ι p) (marker ι e) (marker ι g) (C d₂) (C d₃))
        (A₁ (marker ι x) (marker ι j) (marker ι q) (marker ι b) (C d₂) (C d₃))
        (A₂ (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃)) := by
  rw [mark_symbol,Single.line_eq]
  simp only [affine,E,A₀,A₁,A₂,V,T,H,U,Δ,map_mul,map_sub,map_add,map_neg,map_one,
    map_pow,map_zero,map_ofNat,embed_C,embed_marker ι d₂ d₃]
  rfl

variable [Algebra ℚ R] [Algebra ℚ B]

theorem polynomial_log (ι : R →+* B) (d₂ d₃ : B) (x j q p e g b : R) :
    (polynomial ι d₂ d₃).mark (logOf (symbol x j q p e g b)) =
      logOf (Single.line
        (E (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃))
        (A₀ (marker ι x) (marker ι j) (marker ι q) (marker ι p) (marker ι e) (marker ι g) (C d₂) (C d₃))
        (A₁ (marker ι x) (marker ι j) (marker ι q) (marker ι b) (C d₂) (C d₃))
        (A₂ (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃))) := by
  rw [mark_log _ (cone_symbol _ _ _ _ _ _ _) (symbol_const _ _ _ _ _ _ _), polynomial_symbol]

theorem extract (ι : R →+* B) (d₂ d₃ : B) (x j q p e g b : R)
    {z₀ z₁ z₂ : B⟦X⟧}
    (h₀ : E (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃) * z₀ =
      -A₀ (marker ι x) (marker ι j) (marker ι q) (marker ι p) (marker ι e) (marker ι g) (C d₂) (C d₃))
    (h₁ : E (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃) * z₁ =
      -A₁ (marker ι x) (marker ι j) (marker ι q) (marker ι b) (C d₂) (C d₃))
    (h₂ : E (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃) * z₂ =
      -A₂ (marker ι x) (marker ι j) (marker ι q) (C d₂) (C d₃))
    (n d : ℕ) (hn : 0 < n) :
    Single.sectionY (- (polynomial ι d₂ d₃).mark (logOf (symbol x j q p e g b))) n d =
      (n : ℚ)⁻¹ • coeff d ((C z₀ * X^2 + C z₁ * X + C z₂)^n) := by
  rw [polynomial_log]
  apply Single.extract _ _ _ _ h₀ h₁ h₂ _ _ hn
  all_goals simp [marker,E,A₀,A₁,A₂,V,T,H,U]

end Turns.ReversalMoment.Cone.SingleFace
