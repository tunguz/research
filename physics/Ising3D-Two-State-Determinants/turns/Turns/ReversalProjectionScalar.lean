import Turns.ReversalProjectionTrace

/-! # Introducing an independent amplitude into the scalar law -/
noncomputable section
namespace Turns.ReversalMixed.Raw
open PowerSeries Reversal.ProjectionMoments.Pole

variable {R S : Type*} [CommRing R] [CommRing S]
  (v M B ρ ℓ P E Q χ : R)

def geom (χ ρ ℓ : R) : Poly R →+* R⟦X⟧ :=
  MvPolynomial.eval₂Hom PowerSeries.C ![X*C χ,X*C ρ,X*C ℓ]

theorem geom_map (ψ : R →+* S) (f : Poly R) :
    PowerSeries.map ψ (geom χ ρ ℓ f) =
      geom (ψ χ) (ψ ρ) (ψ ℓ) (MvPolynomial.map ψ f) := by
  rw [geom,geom,MvPolynomial.map_eval₂Hom,MvPolynomial.eval₂Hom_map_hom]
  congr 2
  · ext a; simp
  · funext i
    fin_cases i <;> simp

theorem geom_one (f : Poly R) :
    geom 1 ρ ℓ f = MvPolynomial.eval₂Hom PowerSeries.C ![X,X*C ρ,X*C ℓ] f := by
  simp [geom]

theorem geom_chart (i : Fin 6) :
    geom 1 ρ ℓ (chart v M B (χ*P) (χ*E) (χ*Q) i) =
      geom χ ρ ℓ (chart v M B P E Q i) := by
  fin_cases i <;> simp [geom,chart] <;> ring

theorem geom_scale (n : ℕ) :
    geom 1 ρ ℓ (column v M B (χ*P) (χ*E) (χ*Q) n) =
      geom χ ρ ℓ (column v M B P E Q n) := by
  have hc (x : R) : geom 1 ρ ℓ (MvPolynomial.C x) = geom χ ρ ℓ (MvPolynomial.C x) := by
    simp [geom]
  have hx : geom 1 ρ ℓ (MvPolynomial.X 1) = geom χ ρ ℓ (MvPolynomial.X 1) := by
    simp [geom]
  simp only [column,normalize,map_mul,map_sum,map_pow,Finsupp.prod,map_prod,
    geom_chart,hx,hc]

end Turns.ReversalMixed.Raw
