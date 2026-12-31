import Turns.ReversalStraightFluxRaw
import Turns.ReversalStraightTaylorPick
import Turns.ReversalStraightGrowthTaylor

/-!
# Embedding raw three-axis windows into the graded determinant

The outside variable is thermal. Inside it are the explicit total degree,
the three Laurent phases, the independent moment order, and the explicit
power of a₀. The latter must remain independent until the order is read.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole
open scoped LaurentPolynomial

abbrev EmbedA (K : Type*) [CommRing K] := Explicit.A (Straight.Taylor.Vars K)
abbrev Embed (K : Type*) [CommRing K] := Double (EmbedA K)

variable {K : Type*} [CommRing K]

def embedBase (K : Type*) [CommRing K] : K →+* (Phases (EmbedA K))⟦X⟧ :=
  C.comp (AddMonoidAlgebra.singleZeroRingHom.comp (C.comp (C.comp MvPolynomial.C)))

def embedParam (K : Type*) [CommRing K] (i : Fin 6) : Embed K :=
  C (C (AddMonoidAlgebra.single 0 (C (C (MvPolynomial.X i)))))

def embedA0 (K : Type*) [CommRing K] : Embed K :=
  C (C (AddMonoidAlgebra.single 0 (C X)))

def embedVars (K : Type*) [CommRing K] : Fin 16 → Embed K :=
  ![embedParam K 0 * C X, embedParam K 1 * C X, embedParam K 2 * C X, embedParam K 3,
    embedParam K 4 * C X, C X, embedA0 K, 1, 1, 1,
    C (C (V 0)), C (C (V 1)), C (C (V 2)), C (C (W 0)), C (C (W 1)), C (C (W 2))]

def embedJet (K : Type*) [CommRing K] : Ring K →+* Embed K :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (embedBase K)).comp Decay.expand) (embedVars K)

theorem embedJet_X (K : Type*) [CommRing K] (i : Fin 16) :
    embedJet K (MvPolynomial.X i) = embedVars K i := by
  rw [embedJet,MvPolynomial.eval₂Hom_X']

theorem embedJet_C (K : Type*) [CommRing K] (a : K[T;T⁻¹]) :
    embedJet K (MvPolynomial.C a) = PowerSeries.map (embedBase K) (Decay.expand a) := by
  rw [embedJet,MvPolynomial.eval₂Hom_C]; rfl

theorem embedJet_Y (K : Type*) [CommRing K] :
    embedJet K (MvPolynomial.C (Y K)) = X := by
  rw [embedJet_C,expand_Y,map_X]

theorem embedVars_vi (K : Type*) [CommRing K] (j : Fin 3) :
    embedVars K (vi j) = C (C (V j)) := by fin_cases j <;> rfl

theorem embedVars_zi (K : Type*) [CommRing K] (j : Fin 3) :
    embedVars K (zi j) = C (C (W j)) := by fin_cases j <;> rfl

theorem embedVars_wi (K : Type*) [CommRing K] (j : Fin 3) :
    embedVars K (wi j) = 1 := by fin_cases j <;> rfl

def embedInput (K : Type*) [CommRing K] : Input (PowerSeries (EmbedA K)) :=
  Explicit.family 1 (MvPolynomial.X 3) 1 (MvPolynomial.X 2-2*MvPolynomial.X 4)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4)

end Turns.Reversal.Straight.Infinity.Jet
