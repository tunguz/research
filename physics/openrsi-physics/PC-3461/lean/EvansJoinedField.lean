import EvansJoinedGauge
import EvansGenericBridge

/-! A spatial component of the actual coordinate perturbation is nonzero
in every inner collar, already at time zero and latitude 1/2. We also
identify the no-vector test with these same coordinate components. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans
open Symbol

def compactPoint (s : Rate) {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) : Domain where
  r := (z t)⁻¹
  w := w s
  m := μ
  hr := inv_pos.mpr (mul_pos (by norm_num) (by linarith [(one_lt_inv₀ ht.1).mpr ht.2]))
  hw := by linarith [(Arb.w_bounds s).1]
  hm := hm

theorem compactPoint_t (s : Rate) {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) :
    (compactPoint s ht hm).r / ((compactPoint s ht hm).r + 7/5) = t := by
  have hr := (compactPoint s ht hm).hr
  apply (div_eq_iff (by positivity)).mpr
  change (z t)⁻¹ = t * ((z t)⁻¹ + 7/5)
  have h₁ := ht.1
  have h₂ : 0 < 1 - t := sub_pos.mpr ht.2
  have hz : z t = (5*(1-t))/(7*t) := by unfold z; field_simp; ring
  rw [hz, inv_div]
  field_simp
  ring

theorem joinedField_coframe (s : Rate) (a b g : Amplitude) (τ : ℝ)
    {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hm : μ ∈ Ioo (-1:ℝ) 1) (i j : Fin 4) :
    let p := compactPoint s ht hm
    let L := Geometry.coframe t μ
    (solution (w s) (joinedJet s a b g) τ p).field i.castSucc j.castSucc =
      (p.r+7/5) * (t * (Real.exp (w s * τ) *
        (Lᵀ * Geometry.amplitudes μ (joinedResponse s a b g t) * L) i j)) := by
  dsimp only
  rw [solution_tangent]
  simp only [compactPoint_t]
  rfl

variable {s : Rate} {a b g : Amplitude}
  (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
include hmatch

theorem joinedField_nonzero (ha : a ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : Domain, p.r < δ ∧ p.m = 1/2 ∧ p.w = w s ∧ ∃ i j : Fin 4,
      i ≠ 0 ∧ j ≠ 0 ∧
      (solution (w s) (joinedJet s a b g) 0 p).field i.castSucc j.castSucc ≠ 0 := by
  by_contra! hn
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), Horizon.take (joinedResponse s a b g t) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      physical_radius_limit.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT hd))]
      with t ht hy
    apply Geometry.extract
    intro i j hi hj
    have hm : (1:ℝ)/2 ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
    let p := compactPoint s ht hm
    have h := hn p hy.2 rfl rfl i j hi hj
    rw [joinedField_coframe s a b g 0 ht hm i j,
      Geometry.harmonic_from_coframe _ _ _ hi hj, mul_zero, Real.exp_zero, one_mul] at h
    have hp : 0 < p.r + 7/5 := by have := p.hr; positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')).resolve_left ht.1.ne'
  apply ha
  apply Geometry.seed_take_injective
  let idx : Fin 5 → Fin 10 := ![4,5,6,8,9]
  have read (q : Fin 10 → ℝ) (i : Fin 5) : Horizon.take q i = q (idx i) := by fin_cases i <;> rfl
  funext i
  rw [read]
  apply tendsto_nhds_unique (joinedResponse_leading hmatch (idx i))
  apply tendsto_const_nhds.congr'
  filter_upwards [hz] with t ht
  rw [← read (joinedResponse s a b g t) i, ht, Pi.zero_apply, zero_div]

/-- The normalized Lie test written against the actual spatial entries
of the physical perturbation. The chart metric is divided by x = r + 7/5. -/
theorem joinedField_no_vector (ha : a ≠ 0) {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1)
    (F : Geometry.Vector δ) :
    ¬ (∀ t (ht : t ∈ Ioo (0:ℝ) δ), ∀ τ, ∀ μ (hm : μ ∈ Ioo (-1:ℝ) 1),
      ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ∀ A : Geometry.Angles,
      let p := compactPoint s (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,ht.2.trans_le hd.2⟩) hm
      Geometry.metricDot t μ i j * F.U.val t τ μ A +
      deriv (fun u => Geometry.metric t u i j) μ * (F.V 2).val t τ μ A +
      (∑ l, (Geometry.metric t μ l j * (F.V l).D i t τ μ A +
        Geometry.metric t μ i l * (F.V l).D j t τ μ A)) =
      (solution (w s) (joinedJet s a b g) τ p).field i.castSucc j.castSucc / (p.r+7/5)) := by
  intro h
  apply joinedResponse_no_vector hmatch ha hd F
  intro t ht τ μ hm i j hi hj A
  have hh : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hd.2⟩
  have hp := (compactPoint s hh hm).hr
  rw [h t ht τ μ hm i j hi hj A, joinedField_coframe, mul_div_cancel_left₀ _ (by positivity)]

#print axioms joinedField_no_vector
#print axioms joinedField_coframe
#print axioms joinedField_nonzero
end PC3461.Evans
