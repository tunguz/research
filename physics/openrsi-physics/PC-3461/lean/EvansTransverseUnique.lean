import EvansUnscaleGauge

/-! Uniqueness on either physical interval follows on every compact
subinterval joining the evaluation radius to the junction. No growth
bound at either singular end is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace PC3461.Evans

def radialField (u y : ℝ) : Jet →L[ℝ] Jet :=
  ContinuousLinearMap.pi fun i : Fin 20 =>
    y⁻¹ • ∑ j, Symbol.coeff y u i j • (ContinuousLinearMap.proj j : Jet →L[ℝ] ℝ)

theorem radialField_apply (u y : ℝ) (v : Jet) (i : Fin 20) :
    radialField u y v i = (∑ j, Symbol.coeff y u i j * v j) / y := by
  simp only [radialField, ContinuousLinearMap.pi_apply, smul_apply, sum_apply,
    smul_eq_mul, div_eq_inv_mul]
  rfl

theorem radialField_cont (u : ℝ) :
    ContinuousOn (radialField u) (Ioi 0) := by
  apply continuousOn_clm_apply.mpr
  intro v
  refine continuousOn_pi.mpr fun i => ?_
  simp only [radialField_apply]
  exact (continuousOn_finsetSum _ (fun j _ =>
    (radial_coeff_smooth u i j).continuousOn.mul continuousOn_const)).div
      continuousOn_id (fun y hy => (show 0 < y from hy).ne')

theorem radial_unique_interval {B : ℝ → Jet →L[ℝ] Jet} {f g : ℝ → Jet} {r t : ℝ}
    (hrt : r ≤ t) (hB : ContinuousOn B (Icc r t))
    (hf : ∀ x ∈ Icc r t, HasDerivWithinAt f (B x (f x)) (Icc r t) x)
    (hg : ∀ x ∈ Icc r t, HasDerivWithinAt g (B x (g x)) (Icc r t) x)
    (he : f r = g r ∨ f t = g t) : EqOn f g (Icc r t) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let C : ℝ≥0 := ⟨K,(norm_nonneg _).trans (hK _ (left_mem_Icc.mpr hrt))⟩
  have hv (x : ℝ) (hx : x ∈ Icc r t) : LipschitzOnWith C (B x) univ :=
    ((B x).lipschitzWith.weaken (hK x hx : ‖B x‖₊ ≤ C)).lipschitzOnWith
  have hc : ContinuousOn f (Icc r t) := fun _ hx => (hf _ hx).continuousWithinAt
  have hd : ContinuousOn g (Icc r t) := fun _ hx => (hg _ hx).continuousWithinAt
  rcases he with he|he
  · apply ODE_solution_unique_of_mem_Icc_right (v := fun x v => B x v)
      (s := fun _ => univ) (K := C) _ hc _ (fun _ _ => trivial) hd _ (fun _ _ => trivial) he
    · exact fun _ hx => hv _ (Ico_subset_Icc_self hx)
    · exact fun _ hx => (hf _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    · exact fun _ hx => (hg _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
  · apply ODE_solution_unique_of_mem_Icc_left (v := fun x v => B x v)
      (s := fun _ => univ) (K := C) _ hc _ (fun _ _ => trivial) hd _ (fun _ _ => trivial) he
    · exact fun _ hx => hv _ (Ioc_subset_Icc_self hx)
    · exact fun _ hx => (hf _ (Ioc_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hx)
    · exact fun _ hx => (hg _ (Ioc_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hx)

theorem physicalSum_unique (b : Side) (s : Rate) (a : Amplitude) {V : ℝ → Jet}
    (hv : ∀ y > 0, ∀ i, HasDerivAt (fun t => V t i)
      ((∑ j, Symbol.coeff y (w s) i j * V y j) / y) y)
    (he : physicalSum b s a 1 = V 1) :
    EqOn (physicalSum b s a) V (radialInterval b) := by
  have hi : radialInterval b ⊆ Ioi (0:ℝ) := fun _ hy => radial_positive hy
  have hf (x) (hx : x ∈ radialInterval b) : HasDerivWithinAt (physicalSum b s a)
      (radialField (w s) x (physicalSum b s a x)) (radialInterval b) x :=
    hasDerivWithinAt_pi.mpr fun i => by
      rw [radialField_apply]
      exact physicalSum_within b s a hx i
  have hg (x) (hx : x ∈ radialInterval b) :
      HasDerivAt V (radialField (w s) x (V x)) x :=
    hasDerivAt_pi.mpr fun i => by rw [radialField_apply]; exact hv x (hi hx) i
  intro y hy
  have hs : uIcc 1 y ⊆ radialInterval b := by
    cases b
    · exact ordConnected_Ioc.uIcc_subset ⟨zero_lt_one,le_rfl⟩ hy
    · exact ordConnected_Ici.uIcc_subset le_rfl hy
  have he' : physicalSum b s a (min 1 y) = V (min 1 y) ∨
      physicalSum b s a (max 1 y) = V (max 1 y) := by
    rcases le_total 1 y with h|h
    · exact Or.inl (by rwa [min_eq_left h])
    · exact Or.inr (by rwa [max_eq_left h])
  exact radial_unique_interval (min_le_max : min 1 y ≤ max 1 y)
    ((radialField_cont (w s)).mono (hs.trans hi))
    (fun _ hx => (hf _ (hs hx)).mono hs) (fun _ hx => (hg _ (hs hx)).hasDerivWithinAt)
    he' right_mem_uIcc

#print axioms radial_unique_interval
#print axioms physicalSum_unique
end PC3461.Evans
