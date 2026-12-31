import Magnetization.HalfPositive
import Magnetization.HalfStrict

/-!
# Real-part comparison on a finite ferromagnetic graph

Section 3 permits zero real fields, provided each connected component
contains a positive real field. We express this condition using cuts.

Scaling every cut factor and every activity by a common scalar below one
makes all inequalities strict. Nonvanishing at the limit follows by
pinning a site with strictly positive real field. The constant coefficient
of the resulting affine slice is nonzero by induction, so any interior
zero of that slice would persist under the perturbation.
-/

open Filter Topology

namespace Magnetization

variable {V : Type*} [DecidableEq V] {J : V → V → ℝ} {s : Finset V} {z : V → ℂ}

/-- Each nonempty vertex set contains a positive real field or has a
positive coupling to its complement. Equivalently, each connected component
of the graph with edges `J i j < 1` contains a site where `‖z i‖ < 1`. -/
def FieldInEachComponent (J : V → V → ℝ) (s : Finset V) (z : V → ℂ) : Prop :=
  ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u, ‖z i‖ < 1 ∨ ∃ j ∈ s \ u, J i j < 1

private theorem coupled_field_pin {v : V} (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hc : FieldInEachComponent J (insert v s) z) : FieldInEachComponent J s (pinned J v z) := by
  intro u hus hu
  obtain ⟨i, hi, hx⟩ := hc u (hus.trans (Finset.subset_insert _ _)) hu
  refine ⟨i, hi, ?_⟩
  rw [pinned, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ i v).1]
  rcases hx with h | ⟨j, hj, h⟩
  · exact Or.inl ((mul_le_of_le_one_right (hz i (hus hi)).1.le (hJ i v).2).trans_lt h)
  · obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl ((mul_le_of_le_one_left (hJ i j).1.le (hz i (hus hi)).2).trans_lt h)
    · exact Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨hj, hn⟩, h⟩

private theorem scaled_strict {x t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hx : 0 < x ∧ x ≤ 1) : 0 < t * x ∧ t * x < 1 :=
  ⟨mul_pos ht.1 hx.1, (mul_le_of_le_one_right ht.1.le hx.2).trans_lt ht.2⟩

private theorem scaled_field {w : ℂ} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hw : 0 < ‖w‖ ∧ ‖w‖ ≤ 1) : 0 < ‖(t:ℂ) * w‖ ∧ ‖(t:ℂ) * w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  exact scaled_strict ht hw

/-- Nonvanishing with one positive real field in each component. -/
theorem configSum_ne_zero_of_component (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hJs : ∀ i j, J i j = J j i) (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hc : FieldInEachComponent J s z) : configSum J s z (fun _ ↦ 1) ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [configSum, cutWeight]
    obtain ⟨v, hvm, hx⟩ := hc s (Finset.Subset.refl s) hs
    have hv' : ‖z v‖ < 1 := by simpa using hx
    obtain ⟨s, hv, rfl⟩ : ∃ a : Finset V, v ∉ a ∧ s = insert v a :=
      ⟨s.erase v, Finset.notMem_erase _ _, (Finset.insert_erase hvm).symm⟩
    have hi : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1 :=
      fun i h ↦ hz i (Finset.mem_insert_of_mem h)
    have hpin : ∀ i ∈ s, 0 < ‖pinned J v z i‖ ∧ ‖pinned J v z i‖ ≤ 1 := by
      intro i h
      rw [pinned, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ i v).1]
      exact ⟨mul_pos (hi i h).1 (hJ i v).1,
        (mul_le_of_le_one_right (hi i h).1.le (hJ i v).2).trans (hi i h).2⟩
    let K := fun (t : ℝ) i j ↦ t * J i j
    let Z := fun (t : ℝ) i ↦ (t:ℂ) * z i
    let A := fun (t : ℝ) ↦ configSum (K t) s (pinned (K t) v (Z t)) (fun _ ↦ 1)
    let B := fun (t : ℝ) ↦ minusSum (K t) s v (Z t) (fun _ ↦ 1)
    have hK : K 1 = J := by ext; simp [K]
    have hZ : Z 1 = z := by ext; simp [Z]
    have hA : A 1 ≠ 0 := by
      unfold A
      rw [hK, hZ]
      exact ih s (Finset.ssubset_insert hv) hpin (coupled_field_pin hJ hi hc)
    have hcA : Continuous A := by unfold A K Z configSum cutWeight pinned; fun_prop
    have hcB : Continuous B := by unfold B K Z minusSum cutWeight; fun_prop
    have hbound : ‖B 1‖ ≤ ‖A 1‖ := by
      refine le_of_tendsto_of_tendsto
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (hcB.norm.tendsto 1))
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (hcA.norm.tendsto 1)) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ), hcA.continuousAt.eventually_ne hA
        |>.filter_mono nhdsWithin_le_nhds] with t ht ha
      change ‖B t‖ ≤ ‖A t‖
      by_contra! h
      have hJ' (i j : V) : 0 < K t i j ∧ K t i j < 1 := scaled_strict ht (hJ i j)
      have hJs' (i j : V) : K t i j = K t j i := congrArg (t * ·) (hJs i j)
      have hb := lt_of_le_of_lt (norm_nonneg _) h
      let w := -A t / B t
      have hw : 0 < ‖w‖ ∧ ‖w‖ < 1 := by
        rw [show w = -A t / B t by rfl, norm_div, norm_neg]
        exact ⟨div_pos (norm_pos_iff.mpr ha) hb, (div_lt_one hb).mpr h⟩
      have hu : ∀ i ∈ insert v s, 0 < ‖Function.update (Z t) v w i‖ ∧
          ‖Function.update (Z t) v w i‖ < 1 := by
        intro i h
        rcases Finset.mem_insert.mp h with rfl | h
        · simpa using hw
        · rw [Function.update_of_ne (by rintro rfl; contradiction)]
          exact scaled_field ht (hi i h)
      have hvv := Finset.mem_insert_self v s
      have hh := pin_ne (pin_induction hJ' (pin_step hJ' hJs') _ (Function.update (Z t) v w)
        (fun i h ↦ ⟨(hu i h).1, (hu i h).2.le⟩) ⟨v, hvv, (hu v hvv).2⟩)
      rw [pin_update (K t) hv] at hh
      apply hh
      change A t + (-A t / B t) * B t = 0
      rw [div_mul_cancel₀ _ (norm_pos_iff.mp hb), add_neg_cancel]
    intro he
    rw [configSum_insert J hv] at he
    have hzero : A 1 + z v * B 1 = 0 := by unfold A B; rw [hK, hZ]; exact he
    have heq := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_neg, norm_mul] at heq
    exact (lt_irrefl ‖A 1‖) (calc
      ‖A 1‖ = ‖z v‖ * ‖B 1‖ := heq
      _ ≤ ‖z v‖ * ‖A 1‖ := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ < ‖A 1‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hA) hv')

private theorem config_ratio_tendsto (o : V) (hZ : configSum J s z (fun _ ↦ 1) ≠ 0) :
    Tendsto (fun t : ℝ ↦
      (configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * z i) (spinAt o) /
       configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * z i) (fun _ ↦ 1)).re)
      (𝓝[<] 1) (𝓝 (configSum J s z (spinAt o) / configSum J s z (fun _ ↦ 1)).re) := by
  have ht (f : Finset V → ℂ) :
      Tendsto (fun t : ℝ ↦ configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * z i) f)
        (𝓝[<] 1) (𝓝 (configSum J s z f)) := by
    have h : Continuous (fun t : ℝ ↦ configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * z i) f) := by
      unfold configSum cutWeight
      fun_prop
    simpa only [one_mul, Complex.ofReal_one] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1:ℝ)) (h.tendsto 1)
  exact (Complex.continuous_re.tendsto _).comp ((ht (spinAt o)).div (ht _) hZ)

/-- The comparison itself passes to any point where the partition sum is nonzero. -/
theorem config_half_of_nonzero (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hJs : ∀ i j, J i j = J j i) (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hZ : configSum J s z (fun _ ↦ 1) ≠ 0) : HalfOn J s z := by
  have hZ₀ : configSum J s (radial z) (fun _ ↦ 1) ≠ 0 := by
    have hp := configSum_pos hJ (fun i hi ↦ (hz i hi).1)
    intro h
    change 0 < (configSum J s (radial z) (fun _ ↦ 1)).re at hp
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  intro o ho
  let R := fun (w : V → ℂ) (t : ℝ) ↦
    (configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * w i) (spinAt o) /
     configSum (fun i j ↦ t * J i j) s (fun i ↦ (t:ℂ) * w i) (fun _ ↦ 1)).re
  have hlim : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 ≤ R (radial z) t ∧ R (radial z) t ≤ R z t := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    have hJ' (i j : V) : 0 < t * J i j ∧ t * J i j < 1 := scaled_strict ht (hJ i j)
    have hs' (i j : V) : t * J i j = t * J j i := congrArg (t * ·) (hJs i j)
    have hp := pin_induction (J := fun i j ↦ t * J i j) hJ' (pin_step hJ' hs') s
      (fun i ↦ (t:ℂ) * z i) (fun i hi ↦ ⟨(scaled_field ht (hz i hi)).1,
      (scaled_field ht (hz i hi)).2.le⟩) ⟨o, ho, (scaled_field ht (hz o ho)).2⟩ o ho
    have hr : radial (fun i ↦ (t:ℂ) * z i) = fun i ↦ (t:ℂ) * radial z i := by
      funext i
      simp [radial, abs_of_pos ht.1]
    unfold HalfAt at hp
    rw [hr] at hp
    exact hp.2
  exact ⟨hZ, ge_of_tendsto (config_ratio_tendsto o hZ₀) (hlim.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto (config_ratio_tendsto o hZ₀)
      (config_ratio_tendsto o hZ) (hlim.mono fun _ h ↦ h.2)⟩

/-- Section 3, the half-plane lemma with a positive real field in each component. -/
theorem config_half_component (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hJs : ∀ i j, J i j = J j i) (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hc : FieldInEachComponent J s z) : HalfOn J s z :=
  config_half_of_nonzero hJ hJs hz (configSum_ne_zero_of_component hJ hJs hz hc)

/-- Specialization to a positive real field at every site. -/
theorem config_half_plane (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hJs : ∀ i j, J i j = J j i)
    (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ < 1) : HalfOn J s z := by
  refine config_half_component hJ hJs (fun i hi ↦ ⟨(hz i hi).1, (hz i hi).2.le⟩) ?_
  rintro u hus ⟨i, hi⟩
  exact ⟨i, hi, Or.inl (hz i (hus hi)).2⟩

theorem configSum_ne_zero (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    (hJs : ∀ i j, J i j = J j i) (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ < 1) :
    configSum J s z (fun _ ↦ 1) ≠ 0 :=
  pin_ne (config_half_plane hJ hJs hz)

/-- Single-site real-part comparison, allowing missing edges (cut factor one). -/
theorem config_half_all (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1) (hJs : ∀ i j, J i j = J j i)
    {z : V → ℂ} (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ < 1)
    (hZ : configSum J s z (fun _ ↦ 1) ≠ 0) {o : V} (ho : o ∈ s) :
    (configSum J s (fun i ↦ (‖z i‖ : ℂ)) (spinAt o) /
      configSum J s (fun i ↦ (‖z i‖ : ℂ)) (fun _ ↦ 1)).re ≤
      (configSum J s z (spinAt o) / configSum J s z (fun _ ↦ 1)).re :=
  (config_half_of_nonzero hJ hJs (fun i hi ↦ ⟨(hz i hi).1, (hz i hi).2.le⟩) hZ o ho).2.2

/-- The half-plane lemma in couplings and site fields. We divide all weights
by the weight of the all-plus configuration. A cut edge contributes
`exp (-2 * K i j)` and a minus spin contributes `exp (-2 * (x i + I * t i))`. -/
theorem half_plane_fields {K : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) {x : V → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hc : ∀ u ⊆ s, u.Nonempty →
      ∃ i ∈ u, 0 < x i ∨ ∃ j ∈ s \ u, 0 < K i j) (t : V → ℝ) :
    HalfOn (fun i j ↦ Real.exp (-2 * K i j)) s
      (fun i ↦ Complex.exp (-2 * ((x i : ℂ) + Complex.I * t i))) := by
  have hn (i : V) :
      ‖Complex.exp (-2 * ((x i : ℂ) + Complex.I * t i))‖ = Real.exp (-2 * x i) := by
    simp [Complex.norm_exp, Complex.mul_re]
  refine config_half_component (fun i j ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩)
    (fun i j ↦ by rw [hs i j]) ?_ ?_
  · linarith [hK i j]
  · intro i hi
    rw [hn]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [hx i hi])⟩
  · intro u hus hu
    obtain ⟨i, hi, h⟩ := hc u hus hu
    refine ⟨i, hi, ?_⟩
    rcases h with h | ⟨j, hj, h⟩
    · exact Or.inl ((hn i).trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
    · exact Or.inr ⟨j, hj, Real.exp_lt_one_iff.mpr (by linarith)⟩

end Magnetization
