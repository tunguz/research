import DiskPolar

/- The field germs constructed here require only the closed-interval
system and physical twist law. The disk size is common to all tangent
vectors and all radii and velocities of the spacetime factor. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open Global

variable {a : Space} {s : ℝ} {G P Q W : ℝ → ℝ}

private theorem deriv_right (e : G =ᶠ[𝓝[>] (0:ℝ)] P) :
    deriv G =ᶠ[𝓝[>] (0:ℝ)] deriv P := by
  obtain ⟨r,hr,a⟩ : ∃ r : ℝ, 0 < r ∧ (Ioo 0 r ⊆ {t | G t=P t}) := by
    exact (nhdsGT_basis_of_exists_gt (exists_gt (0:ℝ))).mem_iff.mp e
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
  exact a hy

theorem Extension.punctured (e : Extension a s G P Q W) (h : Twisted a) (hs : s^2 = 1) :
    ∃ ε > 0, ε ≤ 2 ∧ ∀ z, t z ∈ Ioo 0 ε → Pulled a s (make a s G P Q W) z := by
  have i : Ioo (0:ℝ) 2 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ inside ∧ G x = shift s a.G x ∧
      P x = shift s a.P x ∧ Q x = shift s a.Q x ∧ W x = shift s a.ω x ∧
      deriv G x = deriv (shift s a.G) x :=
    Eventually.and i (e.eg.and (e.ep.and (e.eq.and (e.ew.and (deriv_right e.eg)))))
  obtain ⟨b,hb,p⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0:ℝ))).eventually_iff.mp near
  refine ⟨min b 2,lt_min hb (by norm_num),min_le_right _ _,fun z hz => ?_⟩
  obtain ⟨hz',g,p,q,w,d⟩ := p (show t z ∈ Ioo 0 b from
    ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩)
  exact match_point h hs e hz.1 g p q w (d.trans (dshift hs a.model.cg hz'))

/-- Axis filling by a positive analytic metric, its one-form and
the analytic warped Lorentzian expression, with regular-chart equality.
In the spacetime variables R,V,S denote r,dv,dr. -/
theorem filling (h : Twisted a) (hs : s^2 = 1) :
    ∃ (d : Form) (ε : ℝ), 0 < ε ∧ ε ≤ 2 ∧ d.Good ∧ d.A = scale a s ∧
      d.B = scale a (-s) ∧ (∀ z, t z ∈ Ioo 0 ε → Pulled a s d z) ∧
      (∀ v, v ≠ 0 → 0 < d.metric 0 v) ∧
      (∀ v, AnalyticAt ℝ (fun w : Form.Input => d.metric w.1 w.2) (0,v) ∧
        AnalyticAt ℝ (fun w : Form.Input => d.one w.1 w.2) (0,v)) ∧
      ∀ v R V S, AnalyticAt ℝ
        (fun w : Form.Full => d.spacetime w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2)
        ((0,v),R,V,S) := by
  obtain ⟨G,P,Q,W,e⟩ := extension h hs
  have b := good h hs e
  obtain ⟨ε,he,le,p⟩ := e.punctured h hs
  exact ⟨_,ε,he,le,b,rfl,rfl,p,b.positive,fun v =>
    ⟨(b.pair v).1,(b.pair v).2.1⟩,b.full⟩

#print axioms Extension.punctured
#print axioms filling
end PC3461.Disk
end
