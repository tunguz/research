import Turns.ReversalMixedQuadraticSequence
import Turns.ReversalMixedQuadraticProjection

/-!
# Reconstructing the exact moving pole in the valuation ring

Weights tend to zero on the complement of finite sets. The Euler factor
is applied only after obtaining both integral amplitudes from the
undifferentiated projected series.
-/
noncomputable section
namespace Turns.ReversalMixed.QPower
open PowerSeries Reversal.Poles IsUltrametricDist Filter Topology

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
variable {c : ℚ} {x : RepeatScaled c K}

theorem weighted_sum (hc : residue x.M - residue x.B ≠ 0)
    (F : ℕ → ℕ → ℕ → integers K)
    (hz : ∀ j k n, applyF (x.M-x.B) x.M (applyF (x.M-x.B) x.M F) j k n = 0) :
    ∃ u v d : integers K, ∀ n,
      HasSum (fun i : ℕ × ℕ => ((x.ρ:K)^i.1 * (l x:K)^i.2) *
        (integers K).subtype (F i.1 i.2 n))
        ((integers K).subtype (coeff n (moving u v d))) := by
  let φ := (integers K).subtype
  have hl : residue (l x) = 0 := by simp [l,x.i_eq,x.rho_small]
  have hg (z : integers K) (h : residue z = 0) :
      Summable (fun i : ℕ => ‖(z:K)^i‖) := by
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) ((valnorm_lt _).mp h)
  let f := fun i j n => φ (F i j n)
  let W (n : ℕ) (i : ℕ × ℕ) := ((x.ρ:K)^i.1 * (l x:K)^i.2)*f i.1 i.2 n
  let S (n : ℕ) := ∑' i, W n i
  have bound (n : ℕ) (i : ℕ × ℕ) :
      ‖W n i‖ ≤ ‖(x.ρ:K)^i.1‖ * ‖(l x:K)^i.2‖ := by
    unfold W
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_right (by positivity) (F _ _ _).property
  have hw (n : ℕ) : Summable (W n) := by
    apply Summable.of_norm_bounded ((hg _ x.rho_small).mul_norm (hg _ hl))
    intro i
    simpa using bound n i
  have hs (n : ℕ) : ‖S n‖ ≤ 1 := by
    apply le_of_tendsto ((hw n).hasSum.norm)
    filter_upwards with s
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    apply (bound n i).trans
    simp only [norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (l x).property)).trans
      (pow_le_one₀ (norm_nonneg _) x.ρ.property)
  let a := 1-(x.M-x.B)*x.ρ
  let d := x.M-x.B-x.ρ*x.M^2-l x
  have ha : IsUnit a := unit_lift _ (by simp [a,x.rho_small])
  have hd : IsUnit d := unit_lift _ (by simpa [d,x.rho_small,hl] using hc)
  have hf : ∀ j k n, applyF (φ (x.M-x.B)) (φ x.M)
      (applyF (φ (x.M-x.B)) (φ x.M) f) j k n = 0 := by
    intro j k n
    unfold f
    simp only [map_applyF, hz, map_zero]
  have hrec (n : ℕ) : φ a ^2 * S (n+2) - 2 * φ a * φ d * S (n+1) + φ d ^2 * S n = 0 := by
    simp only [a,d,map_sub,map_mul,map_pow,map_one]
    have hh := weighted_recurrence (φ (x.M-x.B)) (φ x.M) (φ x.ρ) (φ (l x)) f hw hf n
    rw [map_sub] at hh
    exact hh
  obtain ⟨u,v,c,hv⟩ := seq ha hd S hs hrec
  exact ⟨u,v,c, fun n => by rw [← hv]; exact (hw n).hasSum⟩

end Turns.ReversalMixed.QPower
