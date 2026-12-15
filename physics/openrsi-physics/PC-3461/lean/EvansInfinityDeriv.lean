import EvansVolterraODE
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The regular singular end. For 0 < t < 1, the substitution r = t u
factors the weighted remainder into the flow at log t and a primitive
whose integrand is the normalized kernel at t = 1. -/

open Set Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Volterra.Input
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Input E)

private def infinityOne : J := ⟨1,zero_lt_one,le_rfl⟩

def infinitySource (w : Space E) : ℝ → E :=
  a.infinity.integrand w infinityOne

theorem infinitySource_cont (w : Space E) :
    ContinuousOn (a.infinitySource w) J := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (a.infinity.body_cont w).comp
    (continuous_const (y := infinityOne) |>.prodMk continuous_id) using 1
  ext u
  exact dite_eq_left u.property

theorem infinitySource_int (w : Space E) (t : J) :
    IntervalIntegrable (a.infinitySource w) volume 0 t.val := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1.le]
  have hi : IntegrableOn (a.infinitySource w) J := a.infinity.int w infinityOne
  exact hi.mono_set (Ioc_subset_Ioc_right t.property.2)

theorem infinitySource_eq (w : Space E) (t : J) :
    a.infinitySource w t.val =
      t.val^(a.n+1) • a.flow (-Real.log t.val) (a.D t (w t) + a.g t) := by
  have eh : times infinityOne t = t := Subtype.ext (one_mul _)
  rw [infinitySource, Data.integrand, dite_eq_left t.property]
  change (t.val^a.n / (1:ℝ)) • ((times infinityOne t).val • a.flow (-Real.log t.val)
    (a.D (times infinityOne t) (w (times infinityOne t)) + a.g (times infinityOne t))) = _
  rw [eh, div_one, smul_smul, pow_succ]

theorem infinitySource_scale
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z) (w : Space E) (t u : J) :
    a.flow (Real.log t.val) (a.infinitySource w (t.val*u.val)) =
      (t.val^a.n) • a.infinity.integrand w t u.val := by
  have he : Real.log t.val + -Real.log (times t u).val = -Real.log u.val := by
    change Real.log t.val + -Real.log (t.val*u.val) = _
    rw [Real.log_mul t.property.1.ne' u.property.1.ne']
    ring
  change a.flow _ (a.infinitySource w (times t u).val) = _
  rw [a.infinitySource_eq, map_smul, add, he, Data.integrand, dite_eq_left u.property]
  change ((t.val*u.val)^(a.n+1)) • _ = (t.val^a.n) •
    ((u.val^a.n / (1:ℝ)) • ((t.val*u.val) • a.flow (-Real.log u.val)
      (a.D (times t u) (w (times t u)) + a.g (times t u))))
  rw [pow_succ, mul_pow, div_one, smul_smul, smul_smul, mul_assoc]

variable [CompleteSpace E]

def infinityPrimitive (w : Space E) (t : ℝ) : E :=
  ∫ r in (0:ℝ)..t, a.infinitySource w r

theorem infinityPrimitive_deriv (w : Space E) (t : J) (ht : t.val < 1) :
    HasDerivAt (a.infinityPrimitive w) (a.infinitySource w t.val) t.val := by
  have hc := a.infinitySource_cont w
  exact intervalIntegral.integral_hasDerivAt_right (a.infinitySource_int w t)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hc.mono Ioo_subset_Ioc_self) _ ⟨t.property.1,ht⟩)
    (hc.continuousAt (Ioc_mem_nhds t.property.1 ht))

theorem infinity_factor
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z)
    {w : Space E} (hw : ∀ t, w t = a.infinity.integral w t) (t : J) :
    a.error w t.val = a.flow (Real.log t.val) (a.infinityPrimitive w t.val) := by
  let F := a.flow (Real.log t.val)
  let f := fun r => F (a.infinitySource w r)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t.val
  rw [mul_zero, mul_one] at he
  rw [infinityPrimitive, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (a.infinitySource_int w t)]
  change _ = ∫ r in 0..t.val, f r
  rw [← he, error_eq, hw t, Data.integral, ← intervalIntegral.integral_of_le zero_le_one,
    pow_succ', mul_smul, ← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  exact Filter.Eventually.of_forall (fun u hu => (a.infinitySource_scale add w t ⟨u,hu⟩).symm)

/-- The physical remainder solves t e' = M e + t^(n+2) (D w + g)
at every interior point of the regular singular interval. -/
theorem infinity_deriv (M : E → E)
    (start : ∀ z, a.flow 0 z = z)
    (add : ∀ s t z, a.flow s (a.flow t z) = a.flow (s+t) z)
    (der : ∀ t z, HasDerivAt (fun s => a.flow s z) (M (a.flow t z)) t)
    {w : Space E} (hw : ∀ t, w t = a.infinity.integral w t)
    (t : J) (ht : t.val < 1) :
    HasDerivAt (a.error w)
      ((1/t.val) • (M (a.error w t.val) +
        t.val^(a.n+2) • (a.D t (w t) + a.g t))) t.val := by
  have h : HasDerivAt Real.log (1/t.val) t.val := by
    rw [one_div]
    exact Real.hasDerivAt_log t.property.1.ne'
  have hp := a.infinityPrimitive_deriv w t ht
  have hF : ContinuousAt (fun r => a.flow (Real.log r)) t.val :=
    a.cFlow.continuousAt.comp h.continuousAt
  have he := deriv_apply hF ((der _ (a.infinityPrimitive w t.val)).scomp t.val h) hp
  have hm : a.error w =ᶠ[𝓝 t.val]
      (fun r => a.flow (Real.log r) (a.infinityPrimitive w r)) := by
    filter_upwards [Ioc_mem_nhds t.property.1 ht] with r hr
    exact a.infinity_factor add hw ⟨r,hr⟩
  apply HasDerivAt.congr_of_eventuallyEq _ hm
  rw [a.infinity_factor add hw t, smul_add, smul_smul]
  have hs : 1/t.val*t.val^(a.n+2) = t.val^(a.n+1) := by
    have hx := t.property.1
    rw [pow_succ t.val (a.n+1)]
    field_simp
  rw [hs]
  rw [a.infinitySource_eq w t, map_smul, add, add_neg_cancel, start] at he
  exact he

#print axioms infinitySource_int
#print axioms infinity_factor
#print axioms infinity_deriv

end PC3461.Evans.Volterra.Input
