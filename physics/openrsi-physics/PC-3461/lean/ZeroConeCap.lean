import ZeroConeForward

/- The endpoint contradiction. The rank identity and regular-cap expansion
are explicit inputs, as are the background and variation equations. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

variable {x y z s r G A b U V : ℝ → ℝ} {w₀ : ℝ}

/-- Variational equation in the fixed-Q coordinate w = −log Q. -/
structure Linear (G A b U V x y z s r : ℝ → ℝ) (w₀ : ℝ) : Prop where
  dx : ∀ w ≥ w₀, HasDerivAt x (row₁ (1/b w) (A w) (y w) (z w)) w
  dy : ∀ w ≥ w₀, HasDerivAt y (row₂ (1/b w) (U w) (y w) (z w) (s w)) w
  dz : ∀ w ≥ w₀, HasDerivAt z (row₃ (1/b w) (G w) (x w) (z w)) w
  ds : ∀ w ≥ w₀, HasDerivAt s (row₄ (1/b w) (G w) (V w) (x w) (z w) (s w) (r w)) w
  dr : ∀ w ≥ w₀, HasDerivAt r (row₅ (1/b w) (U w) (z w) (s w) (r w)) w

theorem Linear.ray (l : Linear G A b U V x y z s r w₀) (h : Return G A b U V w₀) :
    OnRay x y z s r w₀ := by
  intro w hw
  refine ⟨1/b w,G w,A w,U w,V w, ?_⟩
  exact ⟨⟨div_nonneg (by norm_num) (h.down w hw).le,h.t_upper hw⟩,
    ⟨h.g_lower hw,(h.warp w hw).2.le⟩, ⟨(h.a_pos hw).le,h.a_upper hw⟩,
    ⟨(h.u_pos hw).le,h.u_upper hw⟩, ⟨(h.mode w hw).le,h.v_upper hw⟩,
    l.dx w hw,l.dy w hw,l.dz w hw,l.ds w hw,l.dr w hw⟩

/-- Linearized cap expansion. The coefficient k is the right slope variation.
The term involving k is the only potential divergence at fixed Q. -/
structure Cap (x y z s r : ℝ → ℝ) (k : ℝ) : Prop where
  gx : ∃ L, Tendsto x atTop (𝓝 L)
  ay : Tendsto y atTop (𝓝 0)
  bz : Tendsto (fun w => z w - k * Real.exp (w/2)) atTop (𝓝 0)
  us : Tendsto s atTop (𝓝 0)
  vr : Tendsto r atTop (𝓝 0)

theorem Cap.limit (h : Cap x y z s r 0) :
    ∃ L, Tendsto (value x y z s r) atTop (𝓝 L) ∧ L ≤ 0 := by
  obtain ⟨L,hx⟩ := h.gx
  have hz : Tendsto z atTop (𝓝 0) := by simpa using h.bz
  have hy := h.ay
  have hs := h.us
  have hr := h.vr
  refine ⟨energy L 0 0 0 0, ?_, ?_⟩
  · let E := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      energy p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    have he : Continuous E := by
      unfold E energy bilinear c₁ c₂ c₃ c₄ c₅
      fun_prop
    change Tendsto (E ∘ fun w => (x w, y w, z w, s w, r w)) atTop (𝓝 (E (L,0,0,0,0)))
    have ht := (he.tendsto (L,0,0,0,0)).comp
      (hx.prodMk_nhds (hy.prodMk_nhds (hz.prodMk_nhds (hs.prodMk_nhds hr))))
    exact ht
  · simp only [energy, bilinear, c₁, c₂, c₃, c₄, c₅]
    nlinarith only [sq_nonneg L]

/-- A regular return with fixed slope cannot have strictly positive energy. -/
theorem cap_obstruction (h : Return G A b U V w₀)
    (l : Linear G A b U V x y z s r w₀) (c : Cap x y z s r 0) :
    value x y z s r w₀ ≤ 0 := by
  by_contra! hp
  obtain ⟨L,hL,hle⟩ := c.limit
  obtain ⟨w,hw,hw'⟩ := ((eventually_ge_atTop w₀).and
    (hL.eventually_lt_const (hle.trans_lt hp))).exists
  have e : 1 ≤ Real.exp (14/25 * (w-w₀)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hw))
  exact (not_lt_of_ge ((le_mul_of_one_le_left hp.le e).trans
    ((l.ray h).exponential_bound hw))) hw'

/-- The phase derivatives a and d here are those of tan θ in h_L and U_L.
k is the slope derivative in the corresponding h_L direction, allowing
the same scaling of h_L in a, k and j = ∂H/∂h_L. The rank relation is
equation (3) of ADS_ISOLAS, after clearing the square of the slope. -/
theorem fixed_slope_test (h : Return G A b U V w₀)
    (l : Linear G A b U V x y z s r w₀)
    (init : 0 < value x y z s r w₀)
    {a d k j κ : ℝ} (regular : a = 0 → Cap x y z s r k)
    (rank : a = 0 → k = κ^2 * d * j) : a ≠ 0 ∨ d ≠ 0 := by
  by_contra! hd
  obtain ⟨ha,hd⟩ := hd
  have eq : k = 0 := by simp [rank ha,hd]
  have c := regular ha
  rw [eq] at c
  exact (not_lt_of_ge (cap_obstruction h l c)) init

#print axioms Linear.ray
#print axioms Cap.limit
#print axioms cap_obstruction
#print axioms fixed_slope_test
end PC3461.Projection.Zero.Cone
