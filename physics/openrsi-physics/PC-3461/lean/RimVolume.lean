import BridgeBuilt

/- Near either end the normalized angular radius squared vanishes
as the squared proper distance times a smooth positive even factor.
This also controls the composition with the absolute radius of a
Cartesian disk. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Bridge.Rim
open Polar
variable {k : Raw} {s : ℝ}

def weight (b : k.Axis s) := mean (fun t => Real.sqrt (b.D t)) 1

theorem weight_even (b : k.Axis s) : EvenRay b.R (weight b) := by
  refine ⟨mean_smooth (b.D_even.smooth.sqrt (fun _ hx => (b.D_pos _ hx).ne')) 1,?_⟩
  intro x hx
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change Real.sqrt (b.D (t * -x))*t^1=Real.sqrt (b.D (t*x))*t^1
  rw [mul_neg,b.D_even.parity _ (scale_mem hx ht)]

theorem weight_zero (b : k.Axis s) : 0 < weight b 0 := by
  have h := b.D_pos _ (zero_in b.pos)
  simp only [weight,mean,mul_zero,pow_one]
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num
  positivity

theorem along {b : k.Axis s} {t : ℝ} (ht : t ∈ Ico 0 b.R) : k.ray s t ∈ Icc 0 k.L := by
  have u := b.sign
  rcases sq_eq_one_iff.mp u with rfl|rfl
  · rw [Raw.ray_left]
    exact ⟨ht.1,(ht.2.trans b.small).le⟩
  rw [Raw.ray_right]
  exact ⟨sub_nonneg.mpr (ht.2.trans b.small).le,sub_le_self _ ht.1⟩

theorem volume (g : k.Geometry) (b : k.Axis s) {x : ℝ} (hx : x ∈ Ico 0 b.R) :
    k.volume (k.ray s x) - k.volume (k.ray s 0) = s*x^2*weight b x := by
  rcases hx.1.eq_or_lt with e|pos
  · simp [← e]
  let F (t : ℝ) := k.volume (k.ray s (t*x))
  let A (t : ℝ) := Real.sqrt (b.D (t*x))*t^1
  have j : x ∈ ball b.R := ⟨by linarith [b.pos],hx.2⟩
  have m (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*x ∈ Ico 0 b.R :=
    ⟨mul_nonneg ht.1 pos.le,(scale_mem j ht).2⟩
  have c : ContinuousOn F (Icc (0:ℝ) 1) :=
    g.volume_cont.comp (f:=fun t : ℝ => k.ray s (t*x)) (by unfold Raw.ray; fun_prop)
      (fun t ht => along (b:=b) (m t ht))
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (s*x^2*A t) t := by
    have l := m t (Ioo_subset_Icc_self ht)
    have k₁ := b.interior (t:=t*x) ⟨mul_pos ht.1 pos,l.2⟩
    apply ((g.dvolume k₁).comp t
      ((Raw.Axis.dRay k s (t*x)).comp t ((hasDerivAt_id' t).mul_const x))).congr_deriv
    rw [b.volume_rate l]
    unfold A
    ring
  have i : IntervalIntegrable A MeasureTheory.volume 0 1 :=
    integrable (b.D_even.smooth.continuousOn.sqrt) j 1
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c d
    (i.const_mul (s*x^2))
  rw [intervalIntegral.integral_const_mul] at e
  simpa [F,A,weight,mean] using e.symm

theorem even_disk {f : ℝ → ℝ} {R : ℝ} (hr : 0<R) (g : EvenRay R f) :
    ContDiffAt ℝ ∞ (fun z : ℂ => f ‖z‖) 0 := by
  obtain ⟨r,h,h'⟩ := exists_between hr
  have q : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have k := g.descend h h'
  have e : (fun z : ℂ => ‖z‖^2) 0 ∈ Iio (r^2) := by simp [sq_pos_of_pos h]
  have sub : MapsTo (fun z : ℂ => ‖z‖^2) {z | ‖z‖^2 < r^2} (Icc 0 (r^2)) :=
    fun z hz => ⟨sq_nonneg _,le_of_lt hz⟩
  have j := (k.comp (f:=fun z : ℂ => ‖z‖^2) q.contDiffOn sub).contDiffAt
    (q.continuous.continuousAt.eventually (isOpen_Iio.eventually_mem e))
  simpa [Function.comp_def,half] using j

#print axioms weight_even
#print axioms weight_zero
#print axioms volume
#print axioms even_disk
end PC3461.Bridge.Rim
end
