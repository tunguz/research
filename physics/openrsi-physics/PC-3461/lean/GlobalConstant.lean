import GlobalOverlap

/- A flat open germ of the warp profile is enough for homogeneity.
This supplies the density statement used to pass critical points in
the differential argument without postulating a dense regular set. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global

variable {K z m : ℝ} {G P Q : ℝ → ℝ}

def Homogeneous (K m : ℝ) (G P Q : ℝ → ℝ) : Prop :=
  K = 8*m^3*(1-m)^2*(1-2*m) ∧
  ∀ x ∈ I, G x = m ∧ P x = 2*m*(1-m) ∧ Q x = (1-3*m)*(1-x^2)

private theorem zero (Q : ℝ → ℝ) (flat : ∀ᶠ x in 𝓝 z, G x = m) :
    flux Q G z = 0 ∧ HasDerivAt (flux Q G) 0 z := by
  have eq : flux Q G =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [flat.eventually_nhds] with x hx
    have hd := (hasDerivAt_const x m).congr_of_eventuallyEq (f₁ := G) hx
    simp [flux,hd.deriv]
  exact ⟨eq.self_of_nhds,(hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq eq⟩

theorem homogeneous (h : Model K G P Q) (hz : z ∈ J)
    (flat : ∀ᶠ x in 𝓝 z, G x = m) : Homogeneous K m G P Q := by
  have hm : 0 < m := (h.pg _ (Ioo_subset_Icc_self hz)).trans_eq flat.self_of_nhds
  let p := 2*m*(1-m)
  have pf : ∀ᶠ x in 𝓝 z, P x = p := by
    filter_upwards [flat.eventually_nhds, isOpen_Ioo.eventually_mem hz] with x hx hy
    have e := (h.u x hy).unique (zero Q hx).2
    rw [hx.self_of_nhds] at e
    unfold p
    field_simp at e
    linarith
  obtain ⟨gv,gd⟩ := zero Q flat
  obtain ⟨pv,pd⟩ := zero Q pf
  have ug := (h.u z hz).unique gd
  have up := (h.v z hz).unique pd
  rw [flat.self_of_nhds, pf.self_of_nhds] at ug up
  have pp : 0 < p := (h.pp _ (Ioo_subset_Icc_self hz)).trans_eq pf.self_of_nhds
  let q := fun x => Q z + deriv Q z * (x-z) + (3*m-1)*(x-z)^2
  let d := fun x => deriv Q z + (3*m-1)*(2*(x-z))
  let b := fun x : ℝ => ((m,p,q x),(d x,(0:ℝ),(0:ℝ)))
  have flow (x) (_ : x ∈ J) : HasDerivAt b (field K (b x)) x := by
    have dx := (hasDerivAt_id' x).sub_const z
    have dq : HasDerivAt q (d x) x := by
      refine (((dx.const_mul (deriv Q z)).const_add (Q z)).fun_add
        ((dx.pow 2).const_mul (3*m-1))).congr_deriv ?_
      simp [d]
    have dd : HasDerivAt d (-2*1 - 6*(-1)*m) x := by
      refine (((dx.const_mul 2).const_mul (3*m-1)).const_add (deriv Q z)).congr_deriv ?_
      ring
    refine (((hasDerivAt_const x m).prodMk ((hasDerivAt_const x p).prodMk dq)).prodMk
      (dd.prodMk ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_const x (0:ℝ))))).congr_deriv ?_
    simp [field,b]
    constructor <;> linarith
  have ini : state G P Q z = b z := by
    simp [state,b,q,d,gv,pv,flat.self_of_nhds,pf.self_of_nhds]
  have interior := continuation h isOpen_Ioo isPreconnected_Ioo Subset.rfl flow hz ini
  have gg : EqOn G (fun _ => m) I := closed_eq h.cg.continuousOn continuousOn_const
    (fun _ hx => congrArg (fun w => w.1.1) (interior hx))
  have pg : EqOn P (fun _ => p) I := closed_eq h.cp.continuousOn continuousOn_const
    (fun _ hx => congrArg (fun w => w.1.2.1) (interior hx))
  have qq : EqOn Q q I := closed_eq h.cq.continuousOn (by unfold q; fun_prop)
    (fun _ hx => congrArg (fun w => w.1.2.2) (interior hx))
  have ql := qq (left_mem_Icc.mpr h.ordered.le)
  have qr := qq (right_mem_Icc.mpr h.ordered.le)
  rw [h.qa] at ql
  rw [h.qb] at qr
  constructor
  · field_simp at up
    unfold p at up
    linarith
  intro x hx
  refine ⟨gg hx,pg hx,?_⟩
  rw [qq hx]
  unfold q at *
  linear_combination (x-1)/2*ql - (x+1)/2*qr

#print axioms homogeneous
end PC3461.Global
end
