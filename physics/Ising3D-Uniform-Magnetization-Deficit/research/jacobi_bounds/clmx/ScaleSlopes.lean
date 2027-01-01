import PerMean
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Convergence of the scaled signed responses

At a positive scaled field the left and right secants control each
supporting slope. Their limits squeeze the responses to the derivative of
the limiting pressure increment. This also works for bulk magnetization
given only a supporting inequality at each physical field.
-/

namespace Ising3D.Per
open Filter IsingI.Magnetic
open scoped Topology
open private periodic_tangent from PerMean

private theorem limit_of_supports {F : ℕ → ℝ → ℝ} {v : ℕ → ℝ}
    {g : ℝ → ℝ} {t d : ℝ}
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (ht : 0 < t) (hd : HasDerivAt g d t)
    (hs : ∀ᶠ j in atTop, ∀ x : ℝ, 0 ≤ x → F j t + (x-t) * v j ≤ F j x) :
    Tendsto v atTop (𝓝 d) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hsec (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun j => (F j x - F j t) / (x-t)) atTop (𝓝 (slope g t x)) := by
    rw [slope_def_field]
    exact ((hlim x hx).sub (hlim t ht.le)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpos : ∀ᶠ x in 𝓝[<] t, 0 < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)
    have hlt : ∀ᶠ x in 𝓝[<] t, 0 < x ∧ x < t := hpos.and self_mem_nhdsWithin
    obtain ⟨x, ⟨hx, hxt⟩, hx'⟩ := (hlt.and
      ((hslope.mono_left (nhdsLT_le_nhdsNE t)).eventually_const_lt ha)).exists
    filter_upwards [hs, (hsec x hx.le).eventually_const_lt hx'] with j hj hj'
    exact hj'.trans_le ((div_le_iff_of_neg (sub_neg.mpr hxt)).mpr (by
      linarith only [hj x hx.le]))
  · intro b hb
    have hgt : ∀ᶠ x in 𝓝[>] t, t < x := self_mem_nhdsWithin
    obtain ⟨x, htx, hx'⟩ := (hgt.and
      ((hslope.mono_left (nhdsGT_le_nhdsNE t)).eventually_lt_const hb)).exists
    have hx := (ht.trans htx).le
    filter_upwards [hs, (hsec x hx).eventually_lt_const hx'] with j hj hj'
    exact lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr htx)).mpr (by
      linarith only [hj x hx])) hj'

/-- The bulk response from convergence of the rescaled bulk increment. -/
theorem scale_bulk_slope {p : ℝ → ℝ} {H : ℕ → ℝ} {φ : ℕ → ℕ}
    {g : ℝ → ℝ} {t d : ℝ}
    (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h))) (hφ : StrictMono φ)
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto
      (fun j => (φ j : ℝ)^3 * (p (x * H (φ j)) - p 0)) atTop (𝓝 (g x)))
    (ht : 0 < t) (hd : HasDerivAt g d t) :
    Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 d) := by
  refine limit_of_supports (F := fun j x => (φ j : ℝ)^3 * (p (x * H (φ j)) - p 0))
    hlim ht hd ?_
  filter_upwards [hφ.tendsto_atTop.eventually hH] with j hj
  intro x hx
  have h := bulk_tangent (p := p) (fun z _ => hp z)
    (mul_nonneg ht.le hj.le) (mul_nonneg hx hj.le)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (φ j : ℝ)^3 by positivity)]

/-- The signed periodic response from convergence of the rescaled torus increment. -/
theorem scale_periodic_slope {H : ℕ → ℝ} {φ : ℕ → ℕ}
    {g : ℝ → ℝ} {t d : ℝ} (hφ : StrictMono φ)
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto
      (fun j => (φ j : ℝ)^3 * (pressure (x * H (φ j)) (φ j) - pressure 0 (φ j)))
      atTop (𝓝 (g x)))
    (ht : 0 < t) (hd : HasDerivAt g d t) :
    Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * periodicMean (t * H (φ j)) (φ j))
      atTop (𝓝 d) := by
  refine limit_of_supports (F := fun j x => (φ j : ℝ)^3 *
    (pressure (x * H (φ j)) (φ j) - pressure 0 (φ j))) hlim ht hd ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
  let _ : NeZero (φ j) := ⟨hj.ne'⟩
  intro x _
  have h := periodic_tangent (φ j) (t * H (φ j)) (x * H (φ j))
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (φ j : ℝ)^3 by positivity)]

end Ising3D.Per
