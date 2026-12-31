import Turns.ReversalDecayLeading
import Turns.ReversalDecayPressure

/-!
# Building the evaluated sector series from the divided trace identity

The entire projection argument is applied before dividing out the leading
parameter. No separately projected sum is required as input. Division by
six here concerns exact integral formal series, never residues.
-/

noncomputable section
namespace Turns
open Filter Topology IsUltrametricDist
open scoped PowerSeries Polynomial
open Polynomial Decay Decay.PoleGroup

variable {R k K ι : Type*} [CommRing R] [Field k]
    [NormedField K] [IsUltrametricDist K]

namespace Decay.PoleGroup

variable (G : PoleGroup R)

theorem C_right [Nontrivial R] (a : R) : PowerSeries.C a ∈ G.split.right := by
  rw [← coe_C]
  exact G.right_iff.mpr ⟨1,G.away.one_mem,Regular.polynomial _⟩

theorem part_C_mul [Nontrivial R] (a : R) {z : R⟦X⟧} (hz : z ∈ G.split.ambient) :
    G.split.part (PowerSeries.C a * z) = PowerSeries.C a * G.split.part z := by
  obtain ⟨hl,hr⟩ := G.split.part_mem hz
  apply G.part_of_split
  · obtain ⟨A,hA,p,hp,hp'⟩ := G.left_iff.mp hl
    refine G.left_iff.mpr ⟨A,hA,C a * p,?_,?_⟩
    · rw [mul_assoc,hp,coe_mul,coe_C]
    · refine (degree_mul_le _ _).trans_lt ?_
      exact (add_le_add_left degree_C_le _).trans_lt (by rwa [zero_add])
  · rw [← mul_sub]
    exact G.split.rmul (G.C_right _) hr

theorem ambient_div [IsDomain R] [CharZero R] {z : R⟦X⟧}
    (h : -6 * z ∈ G.split.ambient) : z ∈ G.split.ambient := by
  obtain ⟨A,hA,B,hB,q,hq⟩ := G.ambient_iff.mp h
  refine G.ambient_iff.mpr ⟨A,hA,B,hB,?_⟩
  rw [mul_assoc] at hq
  apply FiniteTail.polynomial
  refine ⟨q.natDegree + 1,fun n hn => ?_⟩
  have he := congrArg (PowerSeries.coeff n) hq
  rw [neg_mul,map_neg,PowerSeries.coeff_ofNat_mul,coeff_coe,
    coeff_eq_zero_of_natDegree_lt hn,neg_eq_zero,mul_eq_zero] at he
  exact he.resolve_left (by norm_num)

end Decay.PoleGroup
namespace Projection
variable (φ : R →+* K) (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)
    (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {M B : R} {j₀ j₁ j₂ j₃ z : ι → R⟦X⟧}

theorem Sector.ambient_div [IsDomain R] [CharZero R] {ξ : k} (hξ : ξ ≠ 0)
    {a b c d u : R⟦X⟧} (h : Sector M B a b c d) (he : -6*u = total a b c d) :
    u ∈ (ofResidue ρ hρ hξ).split.ambient := by
  let G := ofResidue ρ hρ hξ
  obtain ⟨hb,hc,hd⟩ := h.ambient ρ hρ hξ
  apply G.ambient_div
  rw [he,total]
  have ha := G.split.rmem (h.mem₀ ρ hρ hξ)
  exact G.split.ambient.add_mem (G.split.ambient.add_mem (G.split.ambient.add_mem ha
    (G.split.ambient.mul_mem (ofNat_mem _ _) hb)) (G.split.ambient.mul_mem (ofNat_mem _ _) hc))
    (G.split.ambient.mul_mem (ofNat_mem _ _) hd)

variable [CompleteSpace K]

include hφ in
theorem weighted_projection [Nontrivial R] (G : PoleGroup R) {w : ι → R} {Q : K} {y : K}
    (hy : ‖y‖ < 1) (hw : Tendsto (φ ∘ w) cofinite (𝓝 0))
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hs : ∀ n : ℕ, 0 < n → HasSum (fun i => φ (w i) * φ (PowerSeries.coeff n (z i)))
      (Q * (Pressure.z (2*n) : K) * y^n)) (n : ℕ) :
    HasSum (fun i => φ (w i) * φ (PowerSeries.coeff n (G.split.part (z i)))) 0 := by
  let f := fun i => PowerSeries.C (w i) * z i
  have hm (i) : f i ∈ G.split.ambient :=
    G.split.ambient.mul_mem (G.split.rmem (G.C_right _)) (hz i)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ j, ‖φ (PowerSeries.coeff j (f i))‖ < ε := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hw ε he] with i hi
    intro j
    rw [dist_zero_right] at hi
    rw [show f i = _ from rfl,PowerSeries.coeff_C_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ _)).trans_lt hi
  have ht : Tendsto (fun i => φ (PowerSeries.coeff 0 (f i))) cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hu ε he] with i hi
    rw [dist_zero_right]
    exact hi _
  obtain ⟨l,hl⟩ := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr ht
  let L := fun m => if m = 0 then l else Q * (Pressure.z (2*m) : K) * y^m
  have hL (m : ℕ) : HasSum (fun i => φ (PowerSeries.coeff m (f i))) (L m) := by
    rcases m.eq_zero_or_pos with rfl|hp
    · simpa [L] using hl
    simpa [L,hp.ne',f,PowerSeries.coeff_C_mul] using hs m hp
  have hd : Tendsto L atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => ‖Q‖ * ‖y‖ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg y) hy).const_mul ‖Q‖
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_gt_atTop 0] with m hm'
    dsimp only [L]
    rw [ite_eq_right hm'.ne',norm_mul,norm_pow,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (norm_intCast_le_one _ _)) (pow_nonneg (norm_nonneg _) _)
  refine (G.ultra_part_zero φ hφ hm hu hL hd n).congr_fun fun i => ?_
  unfold f
  rw [G.part_C_mul _ (hz i),PowerSeries.coeff_C_mul,map_mul]

/-- Construction using only unprojected trace equations in positive degrees.
The zeroth coefficient of the sector sum is unrestricted. -/
def SectorSeries.ofTraces [IsDomain R] [CharZero R]
    (hφ : ∀ x, ‖φ x‖ ≤ 1) {w : ι → R} {Q : K} {y : K}
    (hy : ‖y‖ < 1) (hw : Tendsto (φ ∘ w) cofinite (𝓝 0))
    (h : ∀ i, Sector M B (j₀ i) (j₁ i) (j₂ i) (j₃ i))
    (he : ∀ i, -6*z i = total (j₀ i) (j₁ i) (j₂ i) (j₃ i))
    (hs : ∀ n : ℕ, 0 < n → HasSum (fun i => φ (w i) * φ (PowerSeries.coeff n (z i)))
      (Q * (Pressure.z (2*n) : K) * y^n)) : SectorSeries φ ρ hρ M B ι where
  j₀ := j₀
  j₁ := j₁
  j₂ := j₂
  j₃ := j₃
  z := z
  w := φ ∘ w
  sector := h
  divided := he
  ambient {_} hξ i := (h i).ambient_div ρ hρ hξ (he i)
  vanishes {_} hξ n := weighted_projection φ hφ (ofResidue ρ hρ hξ)
    hy hw (fun i => (h i).ambient_div ρ hρ hξ (he i)) hs n

end Projection
end Turns
