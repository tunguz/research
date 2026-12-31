import Turns.ReversalMomentResidueSingleDefs

/-! # Scope of the normalized single-axis map on the full symbol

Every product below factors through quantities with nonnegative augmented
weight. This lets one apply the face map before multiplying the factors.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone.SingleFace
open PowerSeries LastPole.Tensor

variable {R : Type*} [CommRing R]

def pH (x j p e : R) (i : Fin 3) : S R :=
  let h := Dx (scalar x) τ (D i)
  h + (w^2*invD i) * (2*scalar p+8*scalar e) * (1-τ) * (h + 2*scalar j*(1-τ)) +
    (w^2*scalar p+2*(w^2*scalar e)) * (τ^2*invD i - 2*(2-τ) + D i) +
    scalar j * (τ^2*invD i + D i - 2)

def pU (x j q e g b : R) (i : Fin 3) : S R :=
  (w^2*invD i*(2*scalar g)*(1-τ) + (w*τ*invD i-w)*scalar b) *
    (Dx (scalar x) τ (D i) + 2*scalar j*(1-τ)) +
    (scalar q-w^2*scalar e)*(τ^2*invD i - 2*(2-τ) + D i)

def pPair (R : Type*) [CommRing R] (i j : Fin 3) : S R :=
  D i*(w^2*invD j) + D j*(w^2*invD i) - 2*w^2

private theorem pW_eq (i : Fin 3) :
    τ^2*invD i - 2*(2-τ) + (D i : S R) = Wn τ (D i) * invD i := by
  unfold Wn
  linear_combination (2*(2-τ)-D i) * (invD_D (R:=R) i)

theorem pH_eq (x j p e : R) (i : Fin 3) :
    pH x j p e i = Hn (scalar x) (scalar j) (w^2*scalar p) (w^2*scalar e) τ (D i) * invD i := by
  rw [pH,pW_eq,Hn]
  linear_combination -(Dx (scalar x) τ (D i) + scalar j*(D i-2)) * (invD_D (R:=R) i)

theorem pU_eq (x j q e g b : R) (i : Fin 3) :
    pU x j q e g b i =
      Un (scalar x) (scalar j) (scalar q) (w^2*scalar e) (2*(w^2*scalar g)) (w*scalar b) τ (D i) *
        invD i := by
  rw [pU,pW_eq,Un]
  linear_combination
    (w*scalar b*(Dx (scalar x) τ (D i) + 2*scalar j*(1-τ))) * (invD_D (R:=R) i)

theorem pPair_eq (R : Type*) [CommRing R] (i j : Fin 3) :
    pPair R i j = (w:S R)^2*(D i-D j)^2*invD i*invD j := by
  unfold pPair
  linear_combination
    -(w^2 * (D i*invD j - 2*D j*invD j)) * (invD_D (R:=R) i) -
    (w^2 * (D j*invD i - 2)) * (invD_D (R:=R) j)

theorem cone_pH (x j p e : R) (i : Fin 3) : ConeSeries (pH x j p e i) := by
  rw [pH_eq]
  exact cone_Hn x j p e i

theorem cone_pU (x j q e g b : R) (i : Fin 3) : ConeSeries (pU x j q e g b i) := by
  rw [pU_eq]
  exact cone_Un x j q e g b i

theorem cone_pPair (R : Type*) [CommRing R] (i j : Fin 3) : ConeSeries (pPair R i j) := by
  rw [pPair_eq]
  exact cone_pair i j

theorem packed (x j q p e g b : R) :
    symbol x j q p e g b =
      core (pH x j p e) (pU x j q e g b) -
      scalar e * Δ (scalar x) (scalar j) τ *
        (pPair R 0 1 * (pH x j p e 2 + pU x j q e g b 2) +
         pPair R 1 2 * (pH x j p e 0 + pU x j q e g b 0) +
         pPair R 2 0 * (pH x j p e 1 + pU x j q e g b 1)) := by
  unfold symbol numerator core
  simp only [pH_eq,pU_eq,pPair_eq]
  ring

end Turns.ReversalMoment.Cone.SingleFace
