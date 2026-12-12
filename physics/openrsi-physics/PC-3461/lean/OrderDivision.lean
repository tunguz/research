import OrderDifference
import OrderKerrGraph

/- Divide an arbitrary joint analytic extension by the polynomial
defect, after subtracting its values on the nearby Kerr profiles. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def flat : Frame → Frame := fun z => (z.1,project z.2)
def retract (u : Root) : Root := by
  classical
  exact if h : project u.val ∈ roots then ⟨project u.val,h⟩ else u

variable {u : Root} {t : ℝ}

theorem retract_near (h : ¬nonlinear u) :
    ∀ᶠ v in 𝓝 u, (retract v).val=project v.val ∧ ¬nonlinear (retract v) := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually (kerr_open h)] with v hv
  have i : project v.val ∈ roots := hv
  rw [retract,dite_eq_left i]
  exact ⟨rfl,fun a => a rfl⟩

theorem retract_at (h : ¬nonlinear u) : Tendsto retract (𝓝 u) (𝓝 u) := by
  have z := (retract_near h).self_of_nhds.1.trans (proj_eq h)
  have a : ContinuousAt retract u := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ((project_analytic u.val).continuousAt.comp
      (continuous_subtype_val.continuousAt (x:=u))).congr_of_eventuallyEq
    exact (retract_near h).mono fun _ e => e.1
  simpa only [Subtype.ext z] using a.tendsto

theorem divide {H : Frame → ℝ} (h : ¬nonlinear u) (a : AnalyticAt ℝ H (t,u.val)) :
    ∃ D : Frame → ℝ, AnalyticAt ℝ D (t,u.val) ∧ ∀ᶠ z in 𝓝 (t,u.val),
      H z-H (flat z)=(z.2.2.2-kerr z.2.1 z.2.2.1)*D z := by
  let e : Frame := (0,0,0,1)
  let b := (t,u.val)
  let m : Frame → Frame × Frame := fun z => (z-b,flat z-b)
  have j : m b=0 := by simp [m,b,flat,proj_eq h]
  have f : AnalyticAt ℝ flat b := analyticAt_fst.prod ((project_analytic _).comp analyticAt_snd)
  have c : AnalyticAt ℝ m b :=
    (analyticAt_id.sub analyticAt_const).prod (f.sub analyticAt_const)
  obtain ⟨D,i,l⟩ := Difference.factor a e
  rw [← j] at i l
  refine ⟨D ∘ m,i.comp c,?_⟩
  filter_upwards [c.continuousAt.eventually l] with z q
  have w := q (z.2.2.2-kerr z.2.1 z.2.2.1) (by
    simp only [m,sub_sub_sub_cancel_right]
    ext <;> simp [flat,project,e])
  simpa only [m,b,Function.comp_apply,show ∀ x : Frame, (t,u.val)+(x-(t,u.val))=x from fun x => by rw [add_comm,sub_add_cancel]] using w

theorem zero_jet (h : ¬nonlinear u) : EqOn (jet 2 u) (fun _ => 0) (segment u) := by
  obtain ⟨d,v,y,e,_⟩ := realize (prof u).sys (twist u)
  obtain ⟨m,s,a⟩ := (NegativeAffine.affine_iff v y).mpr (by
    rw [e,NegativeJet.second_zero_iff (prof u).sys (prof u).slope,(prof u).first,(prof u).second]
    exact not_not.mp h)
  rw [e] at a
  have i := uniqueDiffOn_Icc (pos u)
  have c : EqOn (derivWithin (warp u) (segment u)) (fun _ => s) (segment u) := by
    intro x hx
    change derivWithin (prof u).g (Icc 0 (prof u).r) x = s
    rw [derivWithin_congr a (a hx)]
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul s).const_add m).hasDerivWithinAt.derivWithin
      (i x hx)
  intro x hx
  simp only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero,derivWithin_congr c (c hx)]
  exact (hasDerivAt_const x s).hasDerivWithinAt.derivWithin (i x hx)

#print axioms retract_at
#print axioms divide
#print axioms zero_jet
end PC3461.Nodal
end
