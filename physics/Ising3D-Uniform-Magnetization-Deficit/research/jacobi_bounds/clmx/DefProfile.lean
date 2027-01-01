import DefIntegral

/-!
# A lower bound on the pressure excess at every field

At fixed period the bulk tangent at unit field forces the bulk pressure
to diverge. The upper endpoint of the integrated deficit can therefore
be sent to infinity using only nonnegativity of the excess there.
-/

namespace Ising3D.Per
open IsingI.Magnetic Filter
open scoped Topology

/-- The integrated deficit bounds the excess itself, also at negative
fields by spin-flip symmetry. -/
theorem deficit_profile {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (hs : ∀ h n, 0 < n → p h ≤ pressure h n)
    {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n)
    (hm : ∀ h : ℝ, 0 < h → periodicMean h n ≤ homogeneous h /
      (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0))))))
    (x : ℝ) :
    1 / A * Real.log (1 + Real.exp (-(A * ((n:ℝ)^3 * (p x - p 0))))) ≤ excess p n x := by
  obtain ⟨_, _, _, hpos, _⟩ := Ising3D.critical_isotherm_regular_variation
  have h1 := (hpos 1 one_pos).1
  have hbulk : Tendsto (fun y => p y - p 0) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop 0,
      eventually_ge_atTop ((b + p 0 - p 1) / homogeneous 1 + 1)] with y hy hb
    have h := (div_le_iff₀ h1).mp (le_sub_iff_add_le.mpr hb)
    linarith only [h, bulk_tangent (p := p) (fun z _ => hp z) zero_le_one hy]
  have hvol : 0 < (n : ℝ)^3 := by positivity
  have hdecay : Tendsto (fun y => 1 + Real.exp (-(A * ((n:ℝ)^3 * (p y - p 0)))))
      atTop (𝓝 1) := by
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hbulk.const_mul_atTop hvol).const_mul_atTop hA))
    simpa only [Function.comp_def, add_zero] using ht.const_add 1
  have he : p |x| = p x :=
    tendsto_nhds_unique (by simpa only [pressure_abs] using hp |x| :
      Tendsto (pressure x) atTop (𝓝 (p |x|))) (hp x)
  let C := 1 + Real.exp (-(A * ((n:ℝ)^3 * (p x - p 0))))
  have hc : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hlim := ((hc.div hdecay one_ne_zero).log (by unfold C; positivity)).const_mul (1/A)
  rw [div_one] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop |x|] with y hy
  have hd := integrated_deficit hp hA hn hm |x| y (abs_nonneg x) hy
  have hnon : 0 ≤ excess p n y := mul_nonneg hvol.le (sub_nonneg.mpr (hs y n hn))
  have hl := hd.trans (sub_le_self _ hnon)
  rw [excess, pressure_abs, he] at hl
  exact hl

end Ising3D.Per

#print axioms Ising3D.Per.deficit_profile
