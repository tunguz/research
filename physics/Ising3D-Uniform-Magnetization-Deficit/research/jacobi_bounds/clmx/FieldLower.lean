module

public import FieldGKS
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.FreeState
import FieldPair

/-!
The response of the central spin dominates the zero-field susceptibility
of a fixed inner box, up to the product of the two one-point functions.
The mean value theorem is applied in finite volume only.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter

private theorem field_lower_finite {h : ℝ} (hh : 0 < h) {R n : ℕ} (hsub : box R ⊆ box n) :
    h * ((∑ x ∈ box R, freePair n x) - ((box R).card : ℝ) * homogeneous h ^ 2) ≤
      center h n := by
  let o : ↥(box n) := ⟨0, by simp [box, Fintype.mem_piFinset]⟩
  let J := Wall.J (box n)
  let C (s : ℝ) (y : ↥(box n)) := DSS.correlation J (fun _ => s) o y -
    DSS.mean J (fun _ => s) o * DSS.mean J (fun _ => s) y
  let G (s : ℝ) := ∑ y, C s y
  have hsm (s : ℝ) : s • (fun _ : ↥(box n) => (1 : ℝ)) = (fun _ => s) := by
    funext y
    simp
  have hd (s : ℝ) : HasDerivAt (fun t => center t n) (G s) s := by
    simpa only [hsm, one_mul, center, G, C, J, o] using hasDerivAt_mean J (fun _ => 1) o s
  have hc : Continuous (fun t => center t n) :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨t, ⟨ht, hth⟩, he⟩ := exists_hasDerivAt_eq_slope (fun s => center s n) G hh
    hc.continuousOn (fun s _ => hd s)
  have hz : center 0 n = 0 := DSS.mean_zero J o
  rw [hz, sub_zero, sub_zero] at he
  rw [mul_comm, ← le_div_iff₀ hh, ← he]
  let e : ↥(box R) ↪ ↥(box n) :=
    ⟨fun x => ⟨x.val, hsub x.property⟩, fun _ _ hxy =>
      Subtype.ext (congrArg (fun z : ↥(box n) => z.val) hxy)⟩
  calc
    _ = ∑ x : ↥(box R), (freePair n x.val - homogeneous h ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, Finset.sum_coe_sort]
    _ ≤ ∑ y, C t y := by
      apply Finset.sum_le_sum_of_injOn e e.injective.injOn (Finset.subset_univ _)
      · intro x _
        rw [freePair, dite_eq_left (hsub x.property)]
        exact field_cov_lower (box n) o (e x) ht.le hth.le
      · intro y _ _
        exact covariance_nonneg (Wall.J_nonneg (box n)) (fun _ => t) o y

/-- A fixed cube gives a lower bound on the thermodynamic magnetization
at positive field in terms of the critical zero-field susceptibility. -/
theorem field_lower (ν : CriticalState) {h : ℝ} (hh : 0 < h) (R : ℕ) :
    h * (boxSusceptibility ν R - ((box R).card : ℝ) * homogeneous h ^ 2) ≤
      homogeneous h := by
  have hsum := (tendsto_sum_freePair ν R).sub_const (((box R).card : ℝ) * homogeneous h ^ 2)
  refine le_of_tendsto_of_tendsto (hsum.const_mul h) (tendsto_center hh.le) ?_
  filter_upwards [eventually_subset_box (box R)] with n hn
  exact field_lower_finite hh hn

/-- At the reference field the magnetization is at least one sixth of
the susceptibility amplitude, uniformly in the radius. -/
theorem homogeneous_baseField_lower (ν : CriticalState) (R : ℕ) (hR : 0 < R) :
    amplitude ν R / 6 ≤ homogeneous (baseField ν R) := by
  have hb := baseField_pos ν hR
  have hm : 0 ≤ homogeneous (baseField ν R) :=
    (mean_nonneg (fun _ : ↥(box R) => 1) (fun _ => zero_le_one) hb.le).trans
      (boxMean_le_homogeneous hb.le R)
  rcases le_total (amplitude ν R / 6) (homogeneous (baseField ν R)) with h | h
  · exact h
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ) ^ 3 := by
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    rw [box_card_cast]
    calc
      _ ≤ (3 * (R : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hs : ((box R).card : ℝ) * homogeneous (baseField ν R) ^ 2 ≤
      3 / 4 * boxSusceptibility ν R := by
    calc
      _ ≤ 27 * (R : ℝ) ^ 3 * (amplitude ν R / 6) ^ 2 :=
        mul_le_mul hc (pow_le_pow_left₀ hm h _) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [div_pow, amplitude_sq ν hR]
        field_simp
        ring
  apply le_trans _ (field_lower ν hb R)
  linarith only [mul_le_mul_of_nonneg_left hs hb.le, baseField_mul_susceptibility ν hR,
    amplitude_pos ν hR]

end IsingI.Magnetic
end

#print axioms IsingI.Magnetic.field_lower
#print axioms IsingI.Magnetic.homogeneous_baseField_lower
