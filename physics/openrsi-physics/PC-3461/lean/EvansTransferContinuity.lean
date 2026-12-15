import EvansTransferExistence
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Group.FunctionSeries

/- Continuous dependence of the ordinary transfer on a frequency parameter.
The parameter can be a subtype, e.g. the closed sign bracket. -/
open Filter Set Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Evans.Transfer

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Difference estimate for two regular linear systems on a unit panel. -/
theorem sensitivity {B F Y Z : ℝ → E}
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y (B t * Y t) (Icc 0 1) t)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (F t * Z t) (Icc 0 1) t)
    {K D M : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ K)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - F t‖ ≤ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖Z t‖ ≤ M) :
    ‖Y 1 - Z 1‖ ≤ Real.exp K * (‖Y 0 - Z 0‖ + D*M) := by
  let e' (t : ℝ) := B t * Y t - F t * Z t
  have hc : ContinuousOn (Y-Z) (Icc 0 1) :=
    fun t ht => ((hY t ht).sub (hZ t ht)).continuousWithinAt
  have he (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (Y-Z) (e' t) (Ici t) t :=
    ((hY t (Ico_subset_Icc_self ht)).sub (hZ t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hbound (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖e' t‖ ≤ K * ‖(Y-Z) t‖ + D*M := by
    have ht' := Ico_subset_Icc_self ht
    rw [show e' t = B t * (Y-Z) t + (B t - F t) * Z t by
      rw [Pi.sub_apply, mul_sub, sub_mul]; dsimp only [e']; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb t ht') (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hd t ht') (hz t ht') (norm_nonneg _) hD)))
  let P (t : ℝ) := ‖Y 0 - Z 0‖ + D*M*t
  have hp (t : ℝ) : HasDerivAt P (D*M) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (D*M)).const_add ‖Y 0 - Z 0‖)
  have hzero : ‖(Y-Z) 0‖ ≤ P 0 := by simp [P]
  simpa only [P, mul_one, Pi.sub_apply] using
    gronwall (p := fun _ => D*M) hK hc he hzero hp (fun _ _ => mul_nonneg hD hM) hbound

variable {X : Type*} [TopologicalSpace X]

/-- Each member of the family solves its equation independently. No joint
continuity of the solutions is assumed. -/
theorem continuous_endpoint {B Y : X → ℝ → E}
    (hB : Continuous (fun p : X × Icc (0 : ℝ) 1 => B p.1 p.2))
    (h0 : Continuous (fun p => Y p 0))
    (hY : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y p) (B p t * Y p t) (Icc 0 1) t) :
    Continuous (fun p => Y p 1) := by
  let b : C(X × Icc (0 : ℝ) 1, E) := ⟨_, hB⟩
  let A := b.curry
  rw [continuous_iff_continuousAt]
  intro q
  have hz : ContinuousOn (Y q) (Icc 0 1) :=
    fun t ht => (hY q t ht).continuousWithinAt
  let Z : C(Icc (0 : ℝ) 1, E) := ⟨_, hz.domRestrict⟩
  let g (p : X) := Real.exp ‖A p‖ * (‖Y p 0 - Y q 0‖ + ‖A p - A q‖ * ‖Z‖)
  have hc : Continuous g :=
    (Real.continuous_exp.comp A.continuous.norm).mul
      ((h0.sub continuous_const).norm.add
        ((A.continuous.sub continuous_const).norm.mul continuous_const))
  have hg : Tendsto g (𝓝 q) (𝓝 0) := by
    rw [← show g q = 0 by simp [g]]
    exact hc.continuousAt
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hg
  exact sensitivity (hY p) (hY q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (fun t ht => (A p).norm_coe_le_norm ⟨t, ht⟩)
    (fun t ht => (A p - A q).norm_coe_le_norm ⟨t, ht⟩)
    (fun t ht => Z.norm_coe_le_norm ⟨t, ht⟩)

theorem panel_continuous {n m : ℕ} {a : X → ℕ → E} {g : X → ℕ → ℝ}
    {x₀ : X → E} {Y : X → ℝ → E}
    (ha : ∀ i, Continuous (fun p => a p i))
    (hg : ∀ i, Continuous (fun p => g p i))
    (g0 : ∀ p, g p 0 = 1) (gp : ∀ p, ∀ i ∈ Finset.range m, 0 ≤ g p (i+1))
    (h0 : Continuous x₀)
    (hY : ∀ p, Solution n m (a p) (g p) (x₀ p) (Y p)) :
    Continuous (fun p => Y p 1) := by
  have hA : Continuous (fun p : X × Icc (0 : ℝ) 1 => poly n (a p.1) p.2) := by
    unfold poly
    apply continuous_finsetSum
    intro i _
    exact ((continuous_subtype_val.comp continuous_snd).pow i).smul
      ((ha i).comp continuous_fst)
  have hG : Continuous (fun p : X × Icc (0 : ℝ) 1 => poly (m+1) (g p.1) p.2) := by
    unfold poly
    apply continuous_finsetSum
    intro i _
    exact ((continuous_subtype_val.comp continuous_snd).pow i).smul
      ((hg i).comp continuous_fst)
  have hg0 (p : X × Icc (0 : ℝ) 1) : poly (m+1) (g p.1) p.2 ≠ 0 :=
    (zero_lt_one.trans_le (denominator (g0 p.1) (gp p.1) p.2.property.1)).ne'
  have hinit : Continuous (fun p => Y p 0) :=
    h0.congr fun p => (hY p).1.symm
  exact continuous_endpoint
    (B := fun p t => (poly (m+1) (g p) t)⁻¹ • poly n (a p) t)
    ((hG.inv₀ hg0).smul hA) hinit (fun p => (hY p).2)

#print axioms sensitivity
#print axioms continuous_endpoint
#print axioms panel_continuous

end PC3461.Evans.Transfer
