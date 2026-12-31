import Turns.PrecisionDerivativeSum
import Turns.PrecisionWords
import Turns.CycleTracePrincipal

/-!
# From individual Taylor coefficients to the one-unit endpoint

The only word-level input here is an equality on a single rooted word.
All sums over word lengths, principal equations and descent to the untransformed
parameters are consequences.
-/
noncomputable section
namespace Turns.Precision
open CyclicAlgebra CycleSeries PowerSeries Leading Leading.TraceWord

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]

/-- Head of the Taylor identity for a single marked trace. -/
def rawWordCoeff (x : Parameters F) (j n : ℕ) (w : Rooted n) : F :=
  let G := g x.δ (2 / (1 - x.δ))
  (coeff (2*j) (CycleTraceRoot.pointed G (fun i => X * d⁄dX (G i))
    ((lift F).mapMatrix x.block) w.val)).coeff 0

theorem project_root
    {a b u v c d κ s : F} {x : Parameters F}
    (hx : x.Small) (hs : ‖s‖ < 1) (h₃ : ‖(3:F)‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (ht : transform (U₀ (2 / (1 - x.δ))) (M a b u v c d) = x.block)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule x.δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n)
    (hw : ∀ j n (w : Rooted n), rawWordCoeff x j n w = wordCoeff x j n w) :
    PrincipalParts x 0 := by
  apply TraceWord.principal h₃
  apply project_words kernel hx _ (root_decay hs κ)
  intro j
  have hsum : HasSum (fun n => ∑ w : Rooted n, rawWordCoeff x j n w)
      (2 * (κ * (Pressure.z (2*j) : F) * s ^ (2*j))) := by
    unfold Parameters.block at ht
    exact root_hasSum hx.delta.le (bounded_h₀ hx.delta) ha hb hu hv hc hd ht hm j
  simp only [hw] at hsum
  exact hsum

theorem one_unit_endpoint
    {δ a b u v c d κ s : F}
    (hs : ‖s‖ < 1) (h₃ : ‖(3:F)‖ < 1) (hδ : ‖δ‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hrev : a ^ 2 + c ^ 2 = 0)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n)
    (hw : ∀ x : Parameters F, x.Small → ∀ j n (w : Rooted n),
      rawWordCoeff x j n w = wordCoeff x j n w) :
    a = 0 ∧ b = 0 ∧ u * v = 0 ∧ c = 0 := by
  obtain ⟨hi,x,rfl,ht,hx⟩ := exists_transform hδ ha hb hu hv hc hd
  exact (project_root hx hs h₃ ha hb hu hv hc hd ht hm (hw x hx)).scalar_endpoint
    hi ht hrev h₃ hx rfl rfl rfl

end Turns.Precision
