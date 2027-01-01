import PerBase

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS UniqueCFT.Overlap

def PatchBound (b : ℕ) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W]
    {K : V → V → ℝ} {L : W → W → ℝ}
    {D : Finset Site} {e : ↥D ↪ V} {f : ↥D ↪ W} {x : ↥D} {r R : ℕ},
    0 < r → b * r ≤ R → WindowEmbedding K e x R → WindowEmbedding L f x R →
    ∀ (g a : V → ℝ) (h d : W → ℝ),
    (∀ i, g (e i) = h (f i)) → (∀ i, a (e i) = d (f i)) →
    (∀ v, v ∉ Set.range e → a v = 0) → (∀ w, w ∉ Set.range f → d w = 0) →
    (∀ i : ↥D, r < latticeRadius (i.val - x.val) → a (e i) = 0) →
    |(Real.log (part K (g + a)) - Real.log (part K g)) -
      (Real.log (part L (h + d)) - Real.log (part L h))| ≤ Real.log 2

end Ising3D.Per
