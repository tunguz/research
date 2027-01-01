import UniformDeficit
import ScaleNormal
import ScaleIntegral
import ScaleEstimate
import ScaleTail

/-!
# Strict separation for every subsequential critical scaling curve

The finite-size constant, calibration and bounds are fixed before
the choice of subsequence. All limits are of the actual cubic-lattice
Gibbs observables. Integrability is asserted on the whole open ray.
-/
namespace Ising3D
open Per Filter IsingI.Magnetic QFTModel.Ising3D MeasureTheory
open scoped Topology

/-- No uniqueness of the limiting generating function is required. -/
private theorem one_curve {p : ℝ → ℝ} {H : ℕ → ℝ} {A C B q : ℝ}
    (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hA : 0 < A) (hB : 0 < B) (hq : 1 < q)
    (hlim : ∀ t : ℝ, 0 ≤ t → Tendsto
      (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop (𝓝 (B*t^q)))
    (hu : ∀ᶠ n : ℕ in atTop, ∀ h, 0 ≤ excess p n h ∧ excess p n h ≤ C)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h →
      periodicMean h n ≤ homogeneous h / (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0))))))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
      1 / A * Real.log (2 / (1 + Real.exp (-(A * ((n:ℝ)^3 * (p y - p 0)))))) ≤
        excess p n 0 - excess p n y)
    (φ : ℕ → ℕ) (f : ℂ → ℂ) (hφ : StrictMono φ)
    (hf : TendstoLocallyUniformly (fun j => magF (φ j) (H (φ j))) f atTop) :
      let G := fun t : ℝ => B * t^q - Real.log (f t).re
      let u := fun t : ℝ => B * q * t^(q-1)
      let g := fun t : ℝ => u t - scaleResponse f t
      Differentiable ℂ f ∧ f 0 = 1 ∧ (∀ t : ℝ, 1 ≤ (f t).re ∧ (f t).im = 0) ∧
      G 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun j => excess p (φ j) 0 - excess p (φ j) (t * H (φ j))) atTop (𝓝 (G t)) ∧
        1 / A * Real.log (2 / (1 + Real.exp (-(A * (B * t^q))))) ≤ G t ∧ G t ≤ C) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 (u t)) ∧
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * periodicMean (t * H (φ j)) (φ j))
          atTop (𝓝 (scaleResponse f t)) ∧
        HasDerivAt G (g t) t ∧ 0 < u t / (1 + Real.exp (A * (B*t^q))) ∧
        u t / (1 + Real.exp (A * (B*t^q))) ≤ g t) ∧
      IntegrableOn g (Set.Ioi 0) ∧ Real.log 2 / A ≤ (∫ t in Set.Ioi (0 : ℝ), g t) ∧
      (∫ t in Set.Ioi (0 : ℝ), g t) ≤ C := by
  let G := fun t : ℝ => B * t^q - Real.log (f t).re
  let u := fun t : ℝ => B * q * t^(q-1)
  let g := fun t : ℝ => u t - scaleResponse f t
  obtain ⟨he,hz,hreal,hf'⟩ := scale_limit hf
  obtain ⟨hcr,hlog⟩ := scale_log he hreal
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hz' : G 0 = 0 := by simp [G, Real.zero_rpow hq0.ne', hz]
  have hpres (t : ℝ) (ht : 0 ≤ t) :=
    scale_pressure hH hφ ht (hlim t ht) (hf' t) hu hd
  have hpow (t : ℝ) : HasDerivAt (fun s : ℝ => B*s^q) (u t) t := by
    simpa only [u, mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inr hq.le)).const_mul B
  have hdg (t : ℝ) : HasDerivAt G (g t) t := (hpow t).sub (hlog t)
  have hcg : Continuous G := continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt
  have hcu : Continuous u :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hq.le)))
  have hpt (t : ℝ) (ht : 0 < t) :
      Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 (u t)) ∧
      Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * periodicMean (t * H (φ j)) (φ j))
        atTop (𝓝 (scaleResponse f t)) ∧
      HasDerivAt G (g t) t ∧ 0 < u t / (1 + Real.exp (A * (B*t^q))) ∧
      u t / (1 + Real.exp (A * (B*t^q))) ≤ g t := by
    have hb := scale_bulk_slope hp hφ hH
      (fun x hx => (hlim x hx).comp hφ.tendsto_atTop) ht (hpow t)
    have ht' := scale_periodic_slope hφ (fun x _ => hf' x) ht (hlog t)
    exact ⟨hb, ht', hdg t, by unfold u; positivity,
      scale_comparison hH hφ ht (hlim t ht.le) hb ht' hm⟩
  refine ⟨he,hz,hreal,hz',?_,hpt,?_⟩
  · intro t ht
    refine ⟨?_,hpres t ht⟩
    refine (((hlim t ht).comp hφ.tendsto_atTop).sub (hf' t)).congr' ?_
    filter_upwards with j
    simp only [Function.comp_apply, excess]
    ring
  · exact scale_integral hcg.continuousOn hz' (fun t _ => hdg t)
      (hcu.sub hcr).continuousOn (fun t ht => (hpt t ht).2.2.2.1.trans_le (hpt t ht).2.2.2.2)
      (fun t ht => (hpres t ht).2) (scale_tail hA hB hq0 (fun t ht => (hpres t ht).1))

/-- One choice of constants works simultaneously for all positive fields,
all sufficiently large integer sides and all subsequential scaling curves. -/
theorem scaling_limit_deficit :
    ∃ (p : ℝ → ℝ) (A C : ℝ) (ν : CriticalState) (w : NormalizationTest) (δ B : ℝ),
    let H := probeField ν w
    let q := 1 + δ⁻¹
    let X := fun (n : ℕ) (h : ℝ) => (n : ℝ)^3 * (p h - p 0)
    0 < A ∧ 0 < C ∧ 3 < δ ∧ δ < 5 ∧ 0 < B ∧
    (∀ h, Tendsto (freePressure h) atTop (𝓝 (p h))) ∧
    (∀ h, Tendsto (pressure h) atTop (𝓝 (p h))) ∧
    Tendsto H atTop (𝓝[>] 0) ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => X n (t * H n)) atTop (𝓝 (B*t^q))) ∧
    (∀ᶠ n : ℕ in atTop,
      (∀ h, 0 ≤ excess p n h ∧ excess p n h ≤ C) ∧
      (∀ h : ℝ, 0 < h → periodicMean h n ≤ homogeneous h / (1 + Real.exp (-(A * X n h)))) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y →
        1 / A * Real.log ((1 + Real.exp (-(A * X n x))) / (1 + Real.exp (-(A * X n y))))
          ≤ excess p n x - excess p n y) ∧
      (∀ h : ℝ, 1 / A * Real.log (1 + Real.exp (-(A * X n h))) ≤ excess p n h)) ∧
    (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformly (fun j => magF (ψ (φ j)) (H (ψ (φ j)))) f atTop) ∧
    ∀ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ →
      TendstoLocallyUniformly (fun j => magF (φ j) (H (φ j))) f atTop →
      let G := fun t : ℝ => B * t^q - Real.log (f t).re
      let u := fun t : ℝ => B * q * t^(q-1)
      let g := fun t : ℝ => u t - scaleResponse f t
      Differentiable ℂ f ∧ f 0 = 1 ∧ (∀ t : ℝ, 1 ≤ (f t).re ∧ (f t).im = 0) ∧
      G 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun j => excess p (φ j) 0 - excess p (φ j) (t * H (φ j))) atTop (𝓝 (G t)) ∧
        1 / A * Real.log (2 / (1 + Real.exp (-(A * (B * t^q))))) ≤ G t ∧ G t ≤ C) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 (u t)) ∧
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * periodicMean (t * H (φ j)) (φ j))
          atTop (𝓝 (scaleResponse f t)) ∧
        HasDerivAt G (g t) t ∧ 0 < u t / (1 + Real.exp (A * (B*t^q))) ∧
        u t / (1 + Real.exp (A * (B*t^q))) ≤ g t) ∧
      IntegrableOn g (Set.Ioi 0) ∧ Real.log 2 / A ≤ (∫ t in Set.Ioi (0 : ℝ), g t) ∧
      (∫ t in Set.Ioi (0 : ℝ), g t) ≤ C := by
  obtain ⟨p,A,hA,hfree,hp,_,hfin,ν,w,δ,B,hδ,hδ',hB,hH,_,hlim,_⟩ :=
    uniform_magnetization_deficit
  obtain ⟨p',C,hC,_,hp',hs,hu⟩ := periodic_pressure_uniform
  have heq : p' = p := funext fun h => tendsto_nhds_unique (hp' h) (hp h)
  subst p'
  let H := probeField ν w
  have hH' : ∀ᶠ n in atTop, 0 < H n := (tendsto_nhdsWithin_iff.mp hH).2
  have hq : 1 < 1 + δ⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr (by linarith))
  have hc : ∀ᶠ n : ℕ in atTop, ∀ h, 0 ≤ excess p n h ∧ excess p n h ≤ C := by
    filter_upwards [hu,eventually_gt_atTop 0] with n hn hn'
    intro h
    have hn0 : 0 < (n : ℝ)^3 := by positivity
    exact ⟨mul_nonneg hn0.le (sub_nonneg.mpr (hs h n hn')), (le_div_iff₀' hn0).mp (hn h)⟩
  refine ⟨p,A,C,ν,w,δ,B,hA,hC,hδ,hδ',hB,hfree,hp,hH,hlim,?_,
    scale_normal hp hH' hlim,one_curve hp hH' hA hB hq hlim hc (hfin.mono fun _ hn => hn.1) ?_⟩
  · filter_upwards [hc,hfin] with n hn hn' using ⟨hn,hn'⟩
  · filter_upwards [hfin] with n hn
    intro y hy
    simpa only [sub_self,mul_zero,neg_zero,Real.exp_zero,one_add_one_eq_two] using
      hn.2.1 0 y le_rfl hy

end Ising3D

#print axioms Ising3D.scaling_limit_deficit
