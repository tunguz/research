import EvansGeometrySpatial

/-! The six spatial components of the stationary chart suffice to exclude
an arbitrary pure gauge near the future horizon. The time dependence and
the two phase angles of the prospective gauge generator are unrestricted. -/
open Set Filter Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace PC3461.Evans.Geometry

/-- Spatial block of the harmonic tensor in the coordinate basis, after
η = dψ + μ dφ/2. Row and column zero are unused. -/
def harmonic (μ : ℝ) (q : Values) : Matrix Tangent Tangent ℝ :=
  let v := 1-μ^2
  let Y := (3*μ^2-1)/2
  let G := 3*μ
  let J := (3:ℝ)/2
  let h₁ := Y*q 4
  let h₂ := G*q 5
  let h₃ := G*v*q 6
  let h₄ := Y*q 7/v + J*q 8
  let h₅ := J*v*q 9
  let h₆ := v*Y*q 7 - J*v^2*q 8
  !![0, 0, 0, 0;
     0, h₁, h₂, h₃ + μ/2*h₁;
     0, h₂, h₄, h₅ + μ/2*h₂;
     0, h₃ + μ/2*h₁, h₅ + μ/2*h₂, h₆ + μ*h₃ + μ^2/4*h₁]

theorem harmonic_cont (μ : ℝ) (i j : Tangent) :
    Continuous fun q => harmonic μ q i j := by
  fin_cases i <;> fin_cases j <;> simp [harmonic] <;> fun_prop

theorem extract (q : Values)
    (h : ∀ i j : Tangent, i ≠ 0 → j ≠ 0 → harmonic (1/2) q i j = 0) :
    Horizon.take q = 0 := by
  have a := h 1 1 (by decide) (by decide)
  have b := h 1 2 (by decide) (by decide)
  have c := h 1 3 (by decide) (by decide)
  have d := h 2 2 (by decide) (by decide)
  have e := h 2 3 (by decide) (by decide)
  have f := h 3 3 (by decide) (by decide)
  norm_num [harmonic] at a b c d e f
  funext i
  fin_cases i <;> simp [Horizon.take] <;> linarith

/-- Q(t) here represents the normalized response Q_physical(t)/t.
A pure gauge would have to agree even on just this spatial block. -/
def SpatialGauge (lam : ℝ) (Q : Response) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ g : Radial d,
    ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i j : Tangent, i ≠ 0 → j ≠ 0 →
    g.lie t τ μ i j =
      ContinuousMap.const Angles (t * (Real.exp (lam*τ) * harmonic μ (Q t) i j))

theorem vanishing {lam : ℝ} {Q : Response} (hq : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0))
    (hg : SpatialGauge lam Q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Horizon.take (Q t) = 0 := by
  obtain ⟨d,hd,hd',g,h⟩ := hg
  have hsmall := Ioo_mem_nhdsGT hd
  have hlim (τ : ℝ) (μ : ℝ) (hm : μ ∈ Ioo (-1:ℝ) 1)
      (i j : Tangent) (hi : i ≠ 0) (hj : j ≠ 0) :
      Tendsto (fun t => mean (g.lie t τ μ i j)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hz : harmonic μ 0 i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [harmonic]
    have hq' := ((harmonic_cont μ i j).continuousAt.tendsto.comp hq).const_mul
      (Real.exp (lam*τ))
    simp only [hz, mul_zero, Function.comp_apply] at hq'
    apply hq'.congr'
    filter_upwards [hsmall] with t ht
    rw [h t ht τ μ hm i j hi hj, mean_const, mul_div_cancel_left₀ _ ht.1.ne']
  have hf : g.fibreDecay := fun τ μ hm => hlim τ μ hm _ _ (by decide : (1:Tangent) ≠ 0)
    (by decide : (1:Tangent) ≠ 0)
  filter_upwards [hsmall] with t ht
  apply extract
  intro i j hi hj
  have hm : (1:ℝ)/2 ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have he := g.spatial_zero hd' hf ht 0 hm hi hj (hlim 0 _ hm i j hi hj)
  rw [h t ht 0 _ hm i j hi hj, mean_const, mul_zero, Real.exp_zero, one_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ht.1.ne'

theorem seed_take_injective {a : Amplitude} (h : Horizon.take (innerSeed a) = 0) : a = 0 := by
  rw [innerSeed, Horizon.pivot] at h
  funext i
  have hi := congrFun h i
  fin_cases i <;> simp at hi ⊢ <;> exact hi

/-- No arbitrary angle- and time-dependent radial-gauge generator on any
inner collar can produce the spatial entries of a nonzero ingoing mode. -/
theorem no_spatial_gauge {σ lam : ℝ} {a : Amplitude} {Q : Response} (hs : 0 < σ)
    (ha : a ≠ 0)
    (hl : ∀ i, Tendsto (fun t => Q t i / ingoing σ t) (𝓝[>] (0:ℝ)) (𝓝 (innerSeed a i))) :
    ¬ SpatialGauge lam Q := by
  intro h
  have hq : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he := (hl i).mul (ingoing_decay hs)
    rw [mul_zero] at he
    exact he.congr' ((ingoing_ne σ).mono (fun t ht => div_mul_cancel₀ _ ht))
  have hv := vanishing hq h
  apply ha
  apply seed_take_injective
  let idx : Fin 5 → Fin 10 := ![4,5,6,8,9]
  have read (q : Values) (i : Fin 5) : Horizon.take q i = q (idx i) := by fin_cases i <;> rfl
  funext i
  rw [read]
  apply tendsto_nhds_unique (hl (idx i))
  apply tendsto_const_nhds.congr'
  filter_upwards [hv] with t ht
  rw [← read (Q t) i, ht, Pi.zero_apply, zero_div]

theorem inner_obstruction {σ : ℝ} {X Y : Plane} (e : ExteriorEnds σ X Y) (hs : 0 < σ)
    {a : Amplitude} (ha : a ≠ 0) :
    ¬ SpatialGauge (w σ) (fun t => e.transport.eval t (X *ᵥ a)) :=
  no_spatial_gauge hs ha (e.inLimit a)

#print axioms harmonic_cont
#print axioms extract
#print axioms vanishing
#print axioms seed_take_injective
#print axioms no_spatial_gauge
#print axioms inner_obstruction
end PC3461.Evans.Geometry
