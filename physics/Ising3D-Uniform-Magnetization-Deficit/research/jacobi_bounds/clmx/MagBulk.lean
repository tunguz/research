import PerMean

/-!
# Bulk pressure at the magnetic scale

On a fixed uniform partition, the two supporting lines at the ends of
each subinterval control the pressure increment. The difference of the
limiting upper and lower sums telescopes to the mesh size times the
change in the limiting slope.
-/

namespace Ising3D.Per

open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI IsingI.Magnetic Filter
open scoped Topology

/-- Pointwise convergence of supporting slopes determines the limit of
the functions once their values at zero have been fixed. -/
private theorem tendsto_of_tangents {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (h0 : ∀ n, F n 0 = f 0)
    (hF : ∀ᶠ n in atTop, ∀ x y, 0 ≤ x → 0 ≤ y → F n x + (y-x) * G n x ≤ F n y)
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f x + (y-x) * g x ≤ f y)
    (hg : ∀ x, 0 ≤ x → Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
  have grid (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, |F n (k*d) - f (k*d)| < d * (g (k*d) - g 0) + ε := by
    induction k generalizing ε with
    | zero =>
      apply Eventually.of_forall
      intro n
      simpa [h0] using hε
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      let x := (k : ℝ) * d
      have hx : 0 ≤ x := by unfold x; positivity
      have hy := add_nonneg hx hd
      have he := half_pos hε
      filter_upwards [ih _ he, hF,
        ((hg x hx).const_mul d).eventually_const_lt (sub_lt_self _ he),
        ((hg (x+d) hy).const_mul d).eventually_lt_const (lt_add_of_pos_right _ he)]
        with n hn hFn hl hu
      rw [abs_lt] at hn ⊢
      constructor
      · linarith only [hn.1, hl, hFn x (x+d) hx hy, hf (x+d) x hy hx]
      · linarith only [hn.2, hu, hFn (x+d) x hy hx, hf x (x+d) hx hy]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  have hm := (tendsto_const_div_atTop_nhds_zero_nat t).mul_const (g t - g 0)
  rw [zero_mul] at hm
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and (hm.eventually_lt_const he)).exists
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hgk := grid (t/k) (by positivity) k _ he
  rw [mul_div_cancel₀ t hk0] at hgk
  filter_upwards [hgk] with n hn
  rw [Real.dist_eq]
  exact hn.trans (by linarith only [hk'])

private theorem power_tangent {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M / (1+a) * x^(1+a) + (y-x) * (M * x^a) ≤ M / (1+a) * y^(1+a) := by
  have hq : 1 ≤ 1 + a := by linarith
  have hc : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ => M / (1+a) * u^(1+a)) :=
    (convexOn_rpow hq).smul (show 0 ≤ M / (1+a) by positivity)
  have hd := (Real.hasDerivAt_rpow_const (x := x) (Or.inr hq)).const_mul (M / (1+a))
  rw [add_sub_cancel_left, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hd
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- The normalized bulk pressure increment has exponent one larger
than that of the normalized magnetization. -/
theorem scaled_bulk {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    {H : ℕ → ℝ} {M a : ℝ} (ha : 0 < a) (hH : ∀ᶠ n in atTop, 0 < H n)
    (hscale : ∀ t : ℝ, 0 < t → Tendsto
      (fun n : ℕ => (n : ℝ)^3 * (H n * homogeneous (t * H n))) atTop (𝓝 (M * t^a)))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop
      (𝓝 (M / (1+a) * t^(1+a))) := by
  have hM : 0 ≤ M := by
    have h1 := hscale 1 one_pos
    simp only [one_mul, Real.one_rpow, mul_one] at h1
    apply ge_of_tendsto h1
    filter_upwards [hH] with n hn
    have hm : 0 ≤ homogeneous (H n) :=
      le_trans (DSS.mean_nonneg _ (Wall.J_nonneg _) _ (fun _ => hn.le) _)
        (le_ciSup (center_bddAbove _) 0)
    positivity
  refine tendsto_of_tangents
    (F := fun n x => (n : ℝ)^3 * (p (x * H n) - p 0))
    (G := fun n x => (n : ℝ)^3 * (H n * homogeneous (x * H n)))
    (f := fun x => M / (1+a) * x^(1+a)) (g := fun x => M * x^a)
    ?_ ?_ (power_tangent hM ha) ?_ t ht
  · intro n
    simp [Real.zero_rpow (show 1+a ≠ 0 by positivity)]
  · filter_upwards [hH] with n hn
    intro x y hx hy
    have h := bulk_tangent (p := p) (fun z _ => hp z)
      (mul_nonneg hx hn.le) (mul_nonneg hy hn.le)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ)^3 by positivity)]
  · intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · have hc (n : ℕ) : center 0 n = 0 := DSS.mean_zero _ _
      have hz : homogeneous 0 = 0 := by simp [homogeneous, hc]
      simp [hz, Real.zero_rpow ha.ne']
    · exact hscale x hx

end Ising3D.Per

#print axioms Ising3D.Per.scaled_bulk
