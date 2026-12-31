import Magnetization.PlusFieldActivity
import Magnetization.PlusFieldSeries
import Ising.Shared.Criticality.PlusStates.Jensen
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder

/-!
# The one-site plus state in a positive field

At any fixed field, the origin means in nested plus cubes decrease to an
infimum. The same value is obtained at every site along arbitrary finite
exhaustions. In large boxes only a vanishing fraction of sites lack a
given neighbourhood, so the spatial averages converge to this infimum too.

Jensen's inequality then makes the infimum a supporting slope of the
limiting pressure. At positive field the pressure has a derivative,
identifying the plus-state mean with the bulk magnetization. The finite
spin identity and the unit-disk expansion then identify the one-site
mean directly with the stabilized activity series.
-/

namespace Magnetization

open Filter Topology Ising3D IsingGalois

/-- The infinite-volume plus-state spin mean, defined by centred cubes. -/
noncomputable def plusStateMean (K h : ℝ) : ℝ :=
  ⨅ R, plusMagM K h (cube R) 0

variable {K h : ℝ}

private theorem plus_cube_bddBelow (K h : ℝ) :
    BddBelow (Set.range (fun R => plusMagM K h (cube R) 0)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact (siteField_neg_one_lt_mag _ _ _ (lebowitzProd_zero_mem_cube R)).le

/-- Boundary monotonicity gives convergence of the central spin mean. -/
theorem tendsto_plusMagM_origin (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (fun R => plusMagM K h (cube R) 0) atTop (𝓝 (plusStateMean K h)) :=
  tendsto_atTop_ciInf
    (fun R _ hR => plusMag_field_anti hK (fun _ => h)
      (cube_subset_cube hR) (lebowitzProd_zero_mem_cube R))
    (plus_cube_bddBelow K h)

private theorem plusMagM_translate_origin (K h : ℝ) (R : ℕ) (x : Site) :
    plusMagM K h ((cube R).image (· + x)) x = plusMagM K h (cube R) 0 := by
  simpa only [plusMagM, zero_add] using plusMag_field_translate K h (cube R) x 0

/-- Every finite plus-boundary mean dominates the infinite-volume mean. -/
theorem plusStateMean_le_plusMagM (hK : 0 ≤ K) (h : ℝ) {Λ : Finset Site} {x : Site}
    (hx : x ∈ Λ) : plusStateMean K h ≤ plusMagM K h Λ x := by
  obtain ⟨R, hR⟩ := exists_subset_cube (Λ.image (· - x))
  have hsub : Λ ⊆ (cube R).image (· + x) := by
    intro y hy
    exact Finset.mem_image.mpr ⟨y - x, hR (Finset.mem_image_of_mem _ hy), sub_add_cancel y x⟩
  refine (ciInf_le (plus_cube_bddBelow K h) R).trans ?_
  rw [← plusMagM_translate_origin K h R x]
  exact plusMag_field_anti hK (fun _ => h) hsub hx

/-- If the radius-`R` cube about `x` fits, the central mean of the
smaller plus cube bounds the mean at `x` from above. -/
theorem plusMagM_le_origin (hK : 0 ≤ K) (h : ℝ) {Λ : Finset Site} {x : Site} {R : ℕ}
    (hsub : (cube R).image (· + x) ⊆ Λ) :
    plusMagM K h Λ x ≤ plusMagM K h (cube R) 0 := by
  rw [← plusMagM_translate_origin K h R x]
  exact plusMag_field_anti hK (fun _ => h) hsub
    (Finset.mem_image.mpr ⟨0, lebowitzProd_zero_mem_cube R, zero_add x⟩)

/-- The same limit holds at every fixed site along the net of all finite
subsets of the lattice ordered by inclusion. -/
theorem tendsto_plusMagM (hK : 0 ≤ K) (h : ℝ) (x : Site) :
    Tendsto (fun Λ : Finset Site => plusMagM K h Λ x) atTop (𝓝 (plusStateMean K h)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with Λ hΛ
    exact ha.trans_le (plusStateMean_le_plusMagM hK h (Finset.singleton_subset_iff.mp hΛ))
  · intro b hb
    obtain ⟨R, hR⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [eventually_ge_atTop ((cube R).image (· + x))] with Λ hΛ
    exact (plusMagM_le_origin hK h hΛ).trans_lt hR

private theorem plusSpatialMean_box_le (hK : 0 ≤ K) (h : ℝ) (R : ℕ) (L : Fin 3 → ℕ)
    (hL : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ)) :
    let r := ((∏ i, (L i - 2 * R) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)
    plusSpatialMean K h (box L) ≤ plusMagM K h (cube R) 0 * r + (1 - r) := by
  intro r
  have hsub := plusMagInterior_subset_box L R
  have hi : ∑ x ∈ plusMagInterior L R, plusMagM K h (box L) x ≤
      ∑ _x ∈ plusMagInterior L R, plusMagM K h (cube R) 0 :=
    Finset.sum_le_sum fun _ hx => plusMagM_le_origin hK h (cube_image_add_subset_box hx)
  have hb : ∑ x ∈ box L \ plusMagInterior L R, plusMagM K h (box L) x ≤
      ∑ _x ∈ box L \ plusMagInterior L R, (1 : ℝ) :=
    Finset.sum_le_sum fun _ hx => (siteField_mag_lt_one _ _ _ (Finset.mem_sdiff.mp hx).1).le
  have hsum := add_le_add hb hi
  rw [Finset.sum_sdiff hsub, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
    card_box, plusMagInterior_card] at hsum
  rw [plusSpatialMean, card_box, div_le_iff₀ hL]
  refine hsum.trans_eq ?_
  unfold r
  field_simp
  ring

/-- The spatial mean in a box converges to the one-site plus-state mean
as all three side lengths tend to infinity. -/
theorem tendsto_plusSpatialMean_box (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (fun L => plusSpatialMean K h (box L)) atTop (𝓝 (plusStateMean K h)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [plusMag_eventually_card_pos] with L hL
    refine ha.trans_le ?_
    rw [plusSpatialMean, card_box, le_div_iff₀ hL, mul_comm]
    have hsum := Finset.sum_le_sum (s := box L) (fun _ hx => plusStateMean_le_plusMagM hK h hx)
    rwa [Finset.sum_const, nsmul_eq_mul, card_box] at hsum
  · intro b hb
    obtain ⟨R, hR⟩ := exists_lt_of_ciInf_lt hb
    have hr := tendsto_prod_sub_div_card_box (2 * R)
    have ht := (hr.const_mul (plusMagM K h (cube R) 0)).add (hr.const_sub 1)
    rw [mul_one, sub_self, add_zero] at ht
    filter_upwards [plusMag_eventually_card_pos, ht.eventually (gt_mem_nhds hR)] with L hL hlt
    exact (plusSpatialMean_box_le hK h R L hL).trans_lt hlt

/-- Jensen's inequality in each box passes to the thermodynamic limit,
for increments of either sign. -/
theorem plusStateMean_supports_pressure (hK : 0 ≤ K) (h t : ℝ) :
    t * plusStateMean K h ≤ pressure (fun _ => K) (h + t) - pressure (fun _ => K) h := by
  refine le_of_tendsto_of_tendsto ((tendsto_plusSpatialMean_box hK h).const_mul t)
    ((plusMag_tendsto_pressure hK (h + t)).sub (plusMag_tendsto_pressure hK h)) ?_
  filter_upwards [plusMag_eventually_card_pos] with L hL
  have hj := plusMag_siteField_jensen (box L) (siteField_latticeCoupling K)
    (adcsPlusField K (box L) + fun _ => h) t
  rw [add_assoc] at hj
  rw [plusSpatialMean, card_box, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right hj hL.le

/-- At positive field differentiability determines the supporting slope. -/
theorem plusStateMean_eq_bulk (hK : 0 ≤ K) (hh : 0 < h) :
    plusStateMean K h = exAG_mag K h := by
  have hd := exAG_mag_hasDerivAt K hK h hh
  apply le_antisymm
  · refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (show 0 < t from ht), mul_comm]
    exact plusStateMean_supports_pressure hK h t
  · refine le_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff_of_neg (show t < 0 from ht), mul_comm]
    exact plusStateMean_supports_pressure hK h t

/-- Identification with the derivative of the limiting periodic pressure. -/
theorem plusStateMean_eq_magnetization {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    plusStateMean (couplingOf y) h = magnetization y h := by
  rw [chP_aux_magnetization_eq y hy.1 hy.2]
  exact plusStateMean_eq_bulk (p2F_K_nonneg y hy) hh

/-- The origin and the spatial mean in centred plus cubes have the same
positive-field limit, including the uncoupled case `y = 1`. -/
theorem plus_cube_limits {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun R => plusMagM (couplingOf y) h (cube R) 0) atTop (𝓝 (magnetization y h)) ∧
    Tendsto (fun R => plusSpatialMean (couplingOf y) h (cube R)) atTop (𝓝 (magnetization y h)) := by
  rw [← plusStateMean_eq_magnetization hy hh]
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  exact ⟨tendsto_plusMagM_origin hK h,
    tendsto_plusSpatialMean_cube_of_box (tendsto_plusSpatialMean_box hK h)⟩

/-- In the side-length parametrization used for activity stabilization,
the same limit holds along all positive lengths. -/
theorem tendsto_plusSpatialMean_lowT_cube {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun L => plusSpatialMean (couplingOf y) h (lowT_cube L))
      atTop (𝓝 (magnetization y h)) := by
  rw [← plusStateMean_eq_magnetization hy hh]
  have hdiag : Tendsto (fun L : ℕ => (fun _ => L : Fin 3 → ℕ)) atTop atTop := by
    exact tendsto_atTop_atTop.mpr fun b =>
      ⟨Finset.univ.sup b, fun _ hL i => (Finset.le_sup (f := b) (Finset.mem_univ i)).trans hL⟩
  exact (tendsto_plusSpatialMean_box (p2F_K_nonneg y hy) h).comp hdiag

/-- The finite plus-cube activity formula converges to the pressure
derivative at every real positive field, with no small-activity restriction. -/
theorem tendsto_plus_eulerMean {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun L => 1 - 2 * Certificate.eulerMean (lowT_cube L) y (Real.exp (-2 * h)))
      atTop (𝓝 (magnetization y h : ℂ)) := by
  have hy' : Real.exp (-4 * couplingOf y) = y := by
    rw [couplingOf, show -4 * (-(1 / 4) * Real.log y) = Real.log y by ring, Real.exp_log hy.1]
  refine (tendsto_ofReal_iff.mpr (tendsto_plusSpatialMean_lowT_cube hy hh)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hA : (lowT_cube L).Nonempty := by
    rw [← Finset.card_pos, lowT_cube, card_box]
    positivity
  rw [plusSpatialMean_eq_eulerMean _ _ hA, hy']

/-- The infinite plus-state spin mean is given by the convergent
activity series with the stabilized torus coefficients. -/
theorem plusStateMean_eq_series {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    let z : ℂ := Real.exp (-2 * h)
    let a := fun j : ℕ => Polynomial.aeval (y : ℂ) (IsingGalois.G (j+1)) * z^(j+1)
    Summable a ∧ (plusStateMean (couplingOf y) h : ℂ) = 1 + 2 * ∑' j, a j := by
  intro z a
  have hz : ‖z‖ < 1 := by
    rw [show z = (Real.exp (-2 * h) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  rw [plusStateMean_eq_magnetization hy hh]
  exact ⟨summable_plus_series hy' hz,
    tendsto_nhds_unique (tendsto_plus_eulerMean hy hh) (plus_cube_series_limit hy' hz)⟩

end Magnetization
