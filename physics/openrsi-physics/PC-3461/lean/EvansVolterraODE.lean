import EvansVolterra
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating the weighted fixed point at the irregular end.
For 0<t<1 put e(t)=t^(n+1) w(t). The substitution r=t u and
the flow law factor e into the flow at −1/(t v) and a primitive
whose integrand is independent of t. All integrals are Bochner integrals.
-/

open Set Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Volterra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product rule requiring the flow derivative only at a single fixed vector. -/
theorem deriv_apply {F : ℝ → E →L[ℝ] E} {g : ℝ → E} {x : ℝ} {u v : E}
    (hF : ContinuousAt F x) (hd : HasDerivAt (fun t => F t (g x)) u x)
    (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => F t (g t)) (u + F x v) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hd hg ⊢
  have he : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hp := (hF.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hg
  have h := hd.add (he.continuousAt.tendsto.comp hp)
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub]
  module

namespace Input

variable (a : Input E) {v : ℝ}

def error (w : Space E) (x : ℝ) : E :=
  if h : x ∈ J then x ^ (a.n + 1) • w ⟨x,h⟩ else 0

theorem error_eq (w : Space E) (t : J) :
    a.error w t.val = t.val ^ (a.n + 1) • w t :=
  dite_eq_left t.property

private def endpoint : J := ⟨1,zero_lt_one,le_rfl⟩

/-- The fixed primitive is integrable down to zero by the estimate
for the normalized body at t=1 and continuity of the outer linear map. -/
def source (hv : 0 < v) (w : Space E) (r : ℝ) : E :=
  a.flow (1/v) ((a.horizon hv).integrand w endpoint r)

theorem source_cont (hv : 0 < v) (w : Space E) :
    ContinuousOn (a.source hv w) J := by
  apply (a.flow (1/v)).continuous.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  convert ((a.horizon hv).body_cont w).comp
    (continuous_const (y := endpoint) |>.prodMk continuous_id) using 1
  ext u
  exact dite_eq_left u.property

theorem source_int (hv : 0 < v) (w : Space E) (t : J) :
    IntervalIntegrable (a.source hv w) volume 0 t.val := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1.le]
  have hi : IntegrableOn (a.source hv w) J :=
    (a.flow (1/v)).integrable_comp ((a.horizon hv).int w endpoint)
  exact hi.mono_set (Ioc_subset_Ioc_right t.property.2)

variable [CompleteSpace E]

def primitive (hv : 0 < v) (w : Space E) (t : ℝ) : E :=
  ∫ r in (0:ℝ)..t, a.source hv w r

theorem primitive_deriv (hv : 0 < v) (w : Space E) (t : J) (ht : t.val < 1) :
    HasDerivAt (a.primitive hv w) (a.source hv w t.val) t.val := by
  have hc := a.source_cont hv w
  exact intervalIntegral.integral_hasDerivAt_right (a.source_int hv w t)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hc.mono Ioo_subset_Ioc_self) _ ⟨t.property.1,ht⟩)
    (hc.continuousAt (Ioc_mem_nhds t.property.1 ht))

omit [CompleteSpace E] in
theorem source_eq (hv : 0 < v)
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z) (w : Space E) (t : J) :
    a.source hv w t.val =
      (t.val ^ a.n / v) • a.flow (1/(t.val*v)) (a.D t (w t) + a.g t) := by
  have eh : times endpoint t = t := Subtype.ext (one_mul _)
  have ed : 1 / v + clock v (endpoint,t) = 1/(t.val*v) := by
    have ht := t.property.1
    change 1 / v + (1/t.val-1) / (1*v) = 1/(t.val*v)
    field_simp
    ring
  rw [source, Data.integrand, dite_eq_left t.property]
  change a.flow _ ((t.val ^ a.n / v) • a.flow (clock v (endpoint,t))
    (a.D (times endpoint t) (w (times endpoint t)) + a.g (times endpoint t))) = _
  rw [map_smul, add, ed, eh]

omit [CompleteSpace E] in
theorem source_scale (hv : 0 < v)
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z) (w : Space E) (t u : J) :
    a.flow (-(1/(t.val*v))) (a.source hv w (t.val*u.val)) =
      (t.val ^ a.n) • (a.horizon hv).integrand w t u.val := by
  have he : -(1/(t.val*v)) + 1/((times t u).val*v) = clock v (t,u) := by
    have ht := t.property.1
    have hu := u.property.1
    change -(1/(t.val*v)) + 1/(t.val*u.val*v) = (1/u.val-1)/(t.val*v)
    field_simp
    ring
  change a.flow _ (a.source hv w (times t u).val) = _
  rw [a.source_eq hv add, map_smul, add, he, Data.integrand, dite_eq_left u.property]
  change ((t.val*u.val)^a.n/v) • _ = (t.val ^ a.n) • ((u.val ^ a.n/v) • _)
  rw [smul_smul, mul_pow, mul_div_assoc]
  rfl

/-- Undo r=t u and split the propagator at time zero. -/
theorem factor (hv : 0 < v)
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z)
    {w : Space E} (hw : ∀ t, w t = (a.horizon hv).integral w t) (t : J) :
    a.error w t.val = a.flow (-(1/(t.val*v))) (a.primitive hv w t.val) := by
  let F := a.flow (-(1/(t.val*v)))
  let f := fun r => F (a.source hv w r)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t.val
  rw [mul_zero, mul_one] at he
  rw [primitive, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (a.source_int hv w t)]
  change _ = ∫ r in 0..t.val, f r
  rw [← he, error_eq, hw t, Data.integral, ← intervalIntegral.integral_of_le zero_le_one,
    pow_succ', mul_smul, ← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  exact Filter.Eventually.of_forall (fun u hu => (a.source_scale hv add w t ⟨u,hu⟩).symm)

private theorem delay_deriv {t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    HasDerivAt (fun r => -(1/(r*v))) (1/(v*t^2)) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).mul_const v)
    (mul_pos ht hv).ne').neg
  convert h using 1
  field_simp
  ring

/-- The actual unweighted remainder solves the horizon differential equation
on the open interval. Here M is the constant leading matrix, with its sign. -/
theorem horizon_deriv (hv : 0 < v) (M : E → E)
    (start : ∀ z, a.flow 0 z = z)
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z)
    (der : ∀ t z, HasDerivAt (fun s => a.flow s z) (M (a.flow t z)) t)
    {w : Space E} (hw : ∀ t, w t = (a.horizon hv).integral w t)
    (t : J) (ht : t.val < 1) :
    HasDerivAt (a.error w)
      ((1/(v*t.val^2)) • (M (a.error w t.val) +
        t.val^(a.n+2) • (a.D t (w t) + a.g t))) t.val := by
  have h := delay_deriv hv t.property.1
  have hp := a.primitive_deriv hv w t ht
  have hF : ContinuousAt (fun r => a.flow (-(1/(r*v)))) t.val :=
    a.cFlow.continuousAt.comp h.continuousAt
  have he := deriv_apply hF ((der _ (a.primitive hv w t.val)).scomp t.val h) hp
  have hm : a.error w =ᶠ[𝓝 t.val]
      (fun r => a.flow (-(1/(r*v))) (a.primitive hv w r)) := by
    filter_upwards [Ioc_mem_nhds t.property.1 ht] with r hr
    exact a.factor hv add hw ⟨r,hr⟩
  apply HasDerivAt.congr_of_eventuallyEq _ hm
  rw [a.factor hv add hw t, smul_add, smul_smul]
  have hs : 1/(v*t.val^2)*t.val^(a.n+2) = t.val^a.n/v := by
    have hp' := t.property.1
    rw [pow_add]
    field_simp
  rw [hs]
  rw [a.source_eq hv add w t, map_smul, add, neg_add_cancel, start] at he
  exact he

#print axioms source_int
#print axioms factor
#print axioms horizon_deriv

end Input
end PC3461.Evans.Volterra
