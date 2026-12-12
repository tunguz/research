import DiskForms

/- Joint analyticity at the central circle, including all velocities.
The omitted angle is cyclic. The variables R,V,S are the spacetime
radius, time velocity and radial velocity respectively. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Disk
namespace Form
attribute [local fun_prop] analyticAt_fst analyticAt_snd

abbrev Input := Base × Vel
abbrev Full := Input × ℝ × ℝ × ℝ
variable {d : Form}

theorem Good.pair (h : Good d) (v : Vel) :
    AnalyticAt ℝ (fun w : Input => d.metric w.1 w.2) (0,v) ∧
    AnalyticAt ℝ (fun w : Input => d.one w.1 w.2) (0,v) ∧
    AnalyticAt ℝ (fun w : Input => d.block w.1 w.2) (0,v) ∧
    AnalyticAt ℝ (fun w : Input => d.eta w.1 w.2) (0,v) := by
  let x : Input := (0,v)
  have at0 : t x.1 = 0 := by simp [x,t]
  have ax : AnalyticAt ℝ (fun w : Input => t w.1) x := by unfold t; fun_prop
  have aj : AnalyticAt ℝ (fun w : Input => j w.1 w.2) x := by unfold j; fun_prop
  have ar : AnalyticAt ℝ (fun w : Input => r w.1 w.2) x := by unfold r; fun_prop
  have an : AnalyticAt ℝ (fun w : Input => norm2 w.2) x := by unfold norm2; fun_prop
  have ac : AnalyticAt ℝ (fun w : Input => w.2.2.2) x := by fun_prop
  have pull {f : ℝ → ℝ} (a : AnalyticAt ℝ f 0) : AnalyticAt ℝ (fun w : Input => f (t w.1)) x :=
    (show AnalyticAt ℝ f (t x.1) by rwa [at0]).fun_comp (f := fun w : Input => t w.1) ax
  have e : AnalyticAt ℝ (fun w : Input => d.eta w.1 w.2) x :=
    ((analyticAt_const.fun_mul (pull (rem_an h.aw))).fun_mul aj).fun_add
      ((analyticAt_const.fun_mul ((pull h.aw).fun_sub analyticAt_const)).fun_mul ac)
  have b : AnalyticAt ℝ (fun w : Input => d.block w.1 w.2) x :=
    (((pull h.radial).fun_mul an).fun_add ((pull h.defect).fun_mul (aj.fun_pow 2))).fun_add
      ((pull h.angular).fun_mul (((analyticAt_const.fun_mul aj).fun_mul ac).fun_add
        ((ax.fun_mul analyticAt_const).fun_mul (ac.fun_pow 2))))
  exact ⟨b.fun_add ((pull h.ap).fun_mul (e.fun_pow 2)),
    ((((analyticAt_const.fun_mul (pull h.ag.deriv)).fun_mul ar).fun_add
      ((pull h.ap).fun_mul e)).fun_div (pull h.ag) (by rw [at0]; exact h.g.ne')),b,e⟩

theorem Good.full (h : Good d) (v : Vel) (R V S : ℝ) :
    AnalyticAt ℝ (fun w : Full => d.spacetime w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2)
      ((0,v),R,V,S) := by
  let x : Full := ((0,v),R,V,S)
  obtain ⟨_,_,b,e⟩ := h.pair v
  have ax : AnalyticAt ℝ (fun w : Full => t w.1.1) x := by unfold t; fun_prop
  have r1 : AnalyticAt ℝ (fun w : Full => w.2.1*w.2.2.1) x := by fun_prop
  have r2 : AnalyticAt ℝ (fun w : Full => -(w.2.1*w.2.2.1)^2+2*w.2.2.1*w.2.2.2) x := by fun_prop
  have pull {f : ℝ → ℝ} (a : AnalyticAt ℝ f 0) :
      AnalyticAt ℝ (fun w : Full => f (t w.1.1)) x :=
    (show AnalyticAt ℝ f (t x.1.1) by simpa [x,t]).fun_comp (f := fun w : Full => t w.1.1) ax
  have pr : AnalyticAt ℝ Prod.fst x := analyticAt_fst
  exact (((pull h.ag).fun_mul r2).fun_add (b.fun_comp (f := @Prod.fst Input (ℝ × ℝ × ℝ)) pr)).fun_add
    ((pull h.ap).fun_mul (((e.fun_comp (f := @Prod.fst Input (ℝ × ℝ × ℝ)) pr).fun_add r1).fun_pow 2))

#print axioms Good.pair
#print axioms Good.full
end Form
end PC3461.Disk
end
