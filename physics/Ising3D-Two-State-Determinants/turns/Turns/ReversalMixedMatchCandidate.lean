import Turns.ReversalMixedMatchEvaluation

/-!
# Principal equations from a candidate's decaying evaluated Euler rows

In contrast with the actual match, no projection onto separated rows
of the divided trace is needed. Each of the two component rows itself
has decaying coefficients after specialization.
-/

noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Projection Decay.PoleGroup PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem weighted (G : Decay.PoleGroup (integers K)) {w : Multi → integers K}
    {z : Multi → PowerSeries (integers K)} {L : ℕ → K}
    (hw : Tendsto ((integers K).subtype ∘ w) cofinite (𝓝 0))
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hs : ∀ n, HasSum (fun i => (integers K).subtype (w i * coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (j : ℕ) :
    HasSum (fun i => (integers K).subtype (w i) *
      (integers K).subtype (coeff j (G.test (z i)))) 0 := by
  refine test_of_part G (integers K).subtype (fun a => a.prop) hw hz ?_ j
  let a := fun i => C (w i) * z i
  have ha (i) : a i ∈ G.split.ambient :=
    G.split.ambient.mul_mem (G.split.rmem (G.C_right _)) (hz i)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n,
      ‖(integers K).subtype (coeff n (a i))‖ < ε := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hw ε he] with i hi
    intro n
    rw [dist_zero_right] at hi
    dsimp only [a]
    rw [coeff_C_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeff n (z i)).prop).trans_lt hi
  have hs' (n : ℕ) : HasSum (fun i => (integers K).subtype (coeff n (a i))) (L n) := by
    simpa only [a,coeff_C_mul] using hs n
  intro n
  refine (G.ultra_part_zero (integers K).subtype (fun a => a.prop) ha hu hs' hd n).congr_fun
    fun i => ?_
  dsimp only [a]
  rw [G.part_C_mul _ (hz i),coeff_C_mul,map_mul]

private theorem decay (E r l : integers K)
    (he : residue E = 0) (hr : residue r = 0) (hl : residue l = 0) :
    Tendsto ((integers K).subtype ∘ Implicit.weight E r l) cofinite (𝓝 0) := by
  have hg (z : integers K) (hz : residue z = 0) :
      Summable (fun i : ℕ => ‖(z:K)^i‖) := by
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) ((valnorm_lt _).mp hz)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := (hg _ he).mul_norm ((hg _ hr).mul_norm (hg _ hl))
  simpa [Implicit.weight] using hs.tendsto_cofinite_zero

variable [CharZero K]

theorem candidate (h₃ : ‖(3:K)‖ < 1) (E r l P Q B : integers K) (hE : E ≠ 0)
    (he : residue E=0) (hr : residue r=0) (hl : residue l=0) (hb : residue B=1)
    (L : ℕ → ℕ → K)
    (hs : ∀ m ∈ ({1,2}:Finset ℕ), ∀ n, HasSum (fun i : Multi =>
      (integers K).subtype (Implicit.weight E r l i * coeff n
        (Mixed.liftRow (integers K).subtype 1 B P 1 Q m (i.1,i.2.2,i.2.1)))) (L m n))
    (hd : ∀ m ∈ ({1,2}:Finset ℕ), Tendsto (L m) atTop (𝓝 0)) :
    Implicit.Solution (readings K h₃) E r l (Q-1) (P-2) (B-1) := by
  have ht : 1+residue B ≠ 0 := by
    rw [hb,one_add_one_eq_two]
    have hu : IsUnit (2:integers K) := isUnit_iff_exists_inv.mpr ⟨half h₃, half_eq h₃⟩
    simpa only [map_ofNat] using (hu.map residue).ne_zero
  let J (i : Multi) (m : ℕ) := Mixed.liftRow (integers K).subtype 1 B P 1 Q m
    (i.1,i.2.2,i.2.1)
  have sect (i : Multi) : Sector 1 B (J i 0) (J i 1) (J i 2) (J i 3) := by
    apply Reversal.ProjectionMoments.Pole.sector_of_map
      (f := J i) (integers K).subtype (integers K).subtype_injective
    intro m hm
    dsimp only [J]
    rw [Mixed.liftRow_map]
    exact (Mixed.row_local _ _ _ _ _ m hm _).euler
  have hw := decay E r l he hr hl
  refine of_both h₃ E r l B hE ht J (fun _ _ _ => rfl) ?_ ?_
  · exact weighted (g₁ K) (z := fun i => J i 1) hw (fun i =>
      ((sect i).ambient residue unit_lift one_ne_zero).1)
      (hs 1 (by decide)) (hd 1 (by decide))
  exact weighted (g₂ B ht) (z := fun i => J i 2) hw (fun i =>
    ((sect i).ambient residue unit_lift ht).2.1)
    (hs 2 (by decide)) (hd 2 (by decide))

end Turns.ReversalMixed.Match
