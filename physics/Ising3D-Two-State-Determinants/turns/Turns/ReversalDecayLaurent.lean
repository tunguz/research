import Turns.ReversalDecayEuler
import Turns.ReversalDecayUltra

/-!
# Removing negative powers of the expansion variable

Represent a Laurent expansion as X⁻ᵏ z. Its finite negative part belongs to
the complement, so projecting the nonnegative tail gives exactly the proper
part of the original fraction. The shifts k may tend to infinity.
-/
noncomputable section
namespace Turns.Decay.PoleGroup
open Filter IsUltrametricDist Topology
open scoped PowerSeries Polynomial

variable {R : Type*} [CommRing R] (G : PoleGroup R)
    {z f : R⟦X⟧} (k : ℕ)

def tail (z : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff (n+k) z

theorem coeff_tail (z : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (tail k z) = PowerSeries.coeff (n+k) z :=
  PowerSeries.coeff_mk _ _

theorem tail_sub (z f : R⟦X⟧) :
    tail k (z - f * PowerSeries.X ^ k) = tail k z - f := by
  ext n
  rw [coeff_tail, map_sub, map_sub, PowerSeries.coeff_mul_X_pow, coeff_tail]

theorem tail_mul (z : R⟦X⟧) :
    tail k z * PowerSeries.X ^ k = z - (PowerSeries.trunc k z : R⟦X⟧) := by
  rw [eq_sub_iff_add_eq]
  exact (PowerSeries.eq_shift_mul_X_pow_add_trunc k z).symm

theorem tail_regular {A : R[X]} (h : Regular A z) :
    Regular (A * Polynomial.X ^ k) (tail k z) := by
  obtain ⟨p,hp⟩ := h.sub (Regular.polynomial (PowerSeries.trunc k z))
  refine ⟨p,?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_pow,Polynomial.coe_X,
    ← mul_assoc, mul_right_comm, tail_mul, hp]

variable [Nontrivial R] (hX : Polynomial.X ∈ G.away)
include hX

theorem tail_mem (hz : z ∈ G.split.ambient) : tail k z ∈ G.split.ambient := by
  obtain ⟨A,hA,B,hB,h⟩ := G.ambient_iff.mp hz
  refine G.ambient_iff.mpr ⟨A,hA,_,G.away.mul_mem hB (G.away.pow_mem hX k),?_⟩
  rw [← mul_assoc]
  exact tail_regular k h

theorem right_tail_iff : tail k z ∈ G.split.right ↔ z ∈ G.split.right := by
  constructor
  · intro h
    have he : (PowerSeries.X ^ k : R⟦X⟧) ∈ G.split.right := by
      refine G.right_iff.mpr ⟨1,G.away.one_mem,?_⟩
      simpa using (Regular.polynomial (A := (1:R[X])) (Polynomial.X ^ k))
    have hp := G.split.rmul h he
    rw [tail_mul] at hp
    simpa using G.split.right.add_mem hp (G.right_iff.mpr
      ⟨1,G.away.one_mem,Regular.polynomial (PowerSeries.trunc k z)⟩)
  · intro h
    obtain ⟨B,hB,hr⟩ := G.right_iff.mp h
    exact G.right_iff.mpr ⟨_,G.away.mul_mem hB (G.away.pow_mem hX k),tail_regular k hr⟩

/-- Characterization after clearing X⁻ᵏ. -/
theorem laurent_iff (hz : z ∈ G.split.ambient) :
    G.split.part (tail k z) = f ↔
      f ∈ G.split.left ∧ z - f * PowerSeries.X ^ k ∈ G.split.right := by
  rw [← G.right_tail_iff k hX,tail_sub]
  constructor
  · rintro rfl
    exact G.split.part_mem (G.tail_mem k hX hz)
  · rintro ⟨hf,hg⟩
    exact G.part_of_split hf hg

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (φ : R →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {F : ι → R⟦X⟧} {L : ℕ → K} {m : ι → ℕ}

include hφ

theorem laurent_zero
    (hz : ∀ i, F i ∈ G.split.ambient)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n,
      ‖φ (PowerSeries.coeff (n+m i) (F i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (PowerSeries.coeff (n+m i) (F i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (n : ℕ) :
    HasSum (fun i => φ (PowerSeries.coeff n (G.split.part (tail (m i) (F i))))) 0 := by
  apply G.ultra_part_zero φ hφ (fun i => G.tail_mem (m i) hX (hz i)) (L := L) _ _ hd n
  · simpa only [coeff_tail]
  · simpa only [coeff_tail]

end Turns.Decay.PoleGroup
