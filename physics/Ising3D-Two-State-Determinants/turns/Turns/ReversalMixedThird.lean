import Turns.ReversalMixedThirdEuler
import Turns.ReversalMixedAxisThird

/-!
# Comparing the cubic coefficient with the mixed moving pole

The required third-order data are statements about unprojected
logarithms. They refer only to the single index (3,0,0).
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} {x : RepeatScaled c K} {e t : integers K}

structure CubicData (D : LeadingFamily x (p x) 1 e t)
    (hc : residue x.M-residue x.B ≠ 0) : Prop where
  quadratic : Quadratic D hc
  integral : ∃ G : PowerSeries (integers K),
    PowerSeries.map (integers K).subtype G = D.expansion (face 3) 2
  formula : Third.Formula (x.M:K) (x.B:K) (t:K) (D.expansion (face 3) 3)

theorem CubicData.series [CompleteSpace K] (h₃ : ‖(3:K)‖ < 1)
    (hb : residue x.B ≠ 0) {hc : residue x.M-residue x.B ≠ 0}
    (hp : p x ≠ 0) (ht : residue t = -1)
    {D : LeadingFamily x (p x) 1 e t} (h : CubicData D hc) :
    CommonSeries residue (p x) := by
  let := residue_char h₃
  obtain ⟨G,hG⟩ := h.integral
  obtain ⟨L,hf,hL⟩ := Third.Formula.lift (integers K).subtype
    (M := x.M) (B := x.B) (t := t) h.formula
  apply weighted_common hb hc hp D h.quadratic
  exact cubic_projection residue unit_lift hb hc (D.sector (face 3)) (D.divided (face 3))
    (primitive_ambient D hc hG) (hf.left residue unit_lift hc)
    (primitive_euler D (by decide) hG) (primitive_euler D (by decide) hL)
    (hf.third residue ht)

def CubicInput (x : RepeatScaled c K) : Prop :=
  residue x.B ≠ 0 → ∀ hc : residue x.M-residue x.B ≠ 0, p x ≠ 0 →
    ∀ e t : integers K, x.E = p x*e → q x = p x*t → residue t = -1 →
    ∃ D : LeadingFamily x (p x) 1 e t, CubicData D hc

end Turns.ReversalMixed
