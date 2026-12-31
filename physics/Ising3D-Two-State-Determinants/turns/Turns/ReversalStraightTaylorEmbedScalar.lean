import Turns.ReversalStraightTaylorEmbed

/-! # Coordinates of the graded three-axis quotient -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Input.Formula
variable {K : Type*} [CommRing K]

theorem embedSingle {R : Type*} [CommRing R] (e : Exponents) (a : R) :
    φ R (AddMonoidAlgebra.single e (C a)) = C (C (AddMonoidAlgebra.single e a)) := by
  rw [φ,RingHom.comp_apply]
  congr 1
  ext1 n
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  rw [coeff_lift,coeff_C,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases he : e = u <;> by_cases hn : n = 0 <;> simp [he,hn,coeff_C]

theorem embedScalarC {R : Type*} [CommRing R] (a : R) :
    scalar (φ R) (C a) = C (C (AddMonoidAlgebra.single 0 a)) := embedSingle _ _

theorem embedScalarX (R : Type*) [CommRing R] :
    scalar (φ R) X = C X := by
  change φ R (AddMonoidAlgebra.single 0 X) = _
  rw [φ,RingHom.comp_apply,lift,AddMonoidAlgebra.liftNCRingHom_single]
  change C (PowerSeries.map (algebraMap R (Phases R)) X *
    C (AddMonoidAlgebra.single (0:Exponents) 1)) = _
  rw [map_X,show (AddMonoidAlgebra.single (0:Exponents) (1:R)) = 1 from rfl,map_one,mul_one]

theorem embedV (j : Fin 3) :
    φ (EmbedA K) (V j) = C (C (V j)) := by
  simpa only [V,map_one] using embedSingle (R:=EmbedA K) (ProjectionMoments.axis j) 1

theorem embedW (j : Fin 3) :
    φ (EmbedA K) (W j) = C (C (W j)) := by
  simpa only [W,map_one] using embedSingle (R:=EmbedA K) (-ProjectionMoments.axis j) 1

def embedSc (K : Type*) [CommRing K] := scalar (φ (EmbedA K))

theorem embedVal (i : Fin 6) :
    embedSc K (Explicit.val (MvPolynomial.X i)) = embedParam K i := embedScalarC _

theorem embedM : embedSc K (embedInput K).M = 1 := by
  simp [embedInput,Explicit.family,Explicit.val]

theorem embedB : embedSc K (embedInput K).B = embedParam K 3 :=
  embedVal _

theorem embedE : embedSc K (embedInput K).E = embedParam K 1 :=
  embedVal _

theorem embedP : embedSc K (embedInput K).p = embedParam K 0 :=
  embedVal _

theorem embedQ : embedSc K (embedInput K).q = embedParam K 4 :=
  embedVal _

theorem embedRho : embedSc K (embedInput K).ρ = C X := by
  simpa [embedSc,embedInput,Explicit.family,Explicit.val] using embedScalarX (EmbedA K)

theorem embedAlpha : embedSc K (embedInput K).a₀ = embedA0 K * C X := by
  change embedSc K (C (C X) * X) = _
  rw [map_mul,embedSc,embedScalarC,embedScalarX]; rfl

theorem embedL : embedSc K (embedInput K).ℓ = (embedParam K 2 - 2 * embedParam K 4) * C X := by
  change embedSc K (C (C (C (MvPolynomial.X 2 - 2 * MvPolynomial.X 4))) * X) = _
  have ht : embedSc K X = C X := embedScalarX _
  rw [map_mul,ht]
  simp only [map_sub,map_mul,map_ofNat]
  rw [show embedSc K (C (C (C (MvPolynomial.X 2)))) = embedParam K 2 from embedVal _,
      show embedSc K (C (C (C (MvPolynomial.X 4)))) = embedParam K 4 from embedVal _]

end Turns.Reversal.Straight.Infinity.Jet
