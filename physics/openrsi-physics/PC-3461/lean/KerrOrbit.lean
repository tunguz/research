import KerrGram
import KerrInverse

/- The signed shear computed from the physical metric solves the
actual twist equation. In particular the reconstructed matrix
satisfies the original vacuum and axis conditions. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global PositiveReduction PositiveTwist OrbitFlow
variable (p : Horizon) {x : ℝ}

theorem kn : p.k ≠ 0 := sq_pos_iff.mp (p.signed.symm ▸ p.range.pk)
theorem dG (x : ℝ) : HasDerivAt p.G p.s x := Kerr.dG _ _ _
theorem dN (x : ℝ) : HasDerivAt p.N (p.L*(p.v-p.u)*p.G x) x := by
  refine ((((p.dG x).fun_pow 2).const_mul p.L).add_const ((p.u*p.v)^2)).congr_deriv ?_
  unfold s
  ring

theorem dω (hx : x ∈ I) : HasDerivAt p.ω (p.k/(p.G x*p.P x^2)) x := by
  let q := fun t => y t*(p.G t+p.u)
  have dq : HasDerivAt q (p.G x) x := by
    have dy := ((hasDerivAt_id' x).const_add 1).div_const 2
    refine (dy.fun_mul ((p.dG x).add_const p.u)).congr_deriv ?_
    rw [p.warp]
    unfold s z y
    ring
  have eq : p.G x*p.N x-q x*(p.L*(p.v-p.u)*p.G x) =
      p.G x*p.u^2*p.w*(1-p.u) := by
    unfold q N L
    rw [p.warp]
    unfold ρ w y z
    ring
  have o : p.ω = fun t => (p.b*p.r*p.v^2/(p.a*p.u))*(q t/p.N t) := by
    funext t
    unfold Horizon.ω q
    ring
  rw [o]
  refine (((dq.fun_div (p.dN x) (p.pn x).ne').const_mul _)).congr_deriv ?_
  rw [eq,p.norm,k,R]
  field_simp [p.pu.ne',p.pv.ne',p.pw.ne',p.pr.ne',p.an,(p.pn x).ne',(p.pg hx).ne']
  rw [p.au,R]
  field_simp [p.pu.ne']
  ring

theorem dshear (hx : x ∈ I) : HasDerivAt p.shear (|p.k|/(p.G x*p.P x^2)) x := by
  refine ((p.dω hx).const_mul p.sign).congr_deriv ?_
  rw [← mul_div_assoc,p.sign_mul]

theorem smooth : ContDiffOn ℝ ∞ p.shear I := by
  have hn (x : ℝ) : p.a*p.u*p.N x ≠ 0 := mul_ne_zero (mul_ne_zero p.an p.pu.ne') (p.pn x).ne'
  unfold shear Horizon.ω
  refine contDiffOn_const.mul (ContDiffOn.div ?_ ?_ (fun x _ => hn x))
  · unfold y G Kerr.G
    fun_prop
  unfold N G Kerr.G
  fun_prop

theorem axes : AxisData (-1) 1 p.G p.P (fun x => p.Q x/p.G x) p.shear :=
  axisData_of_profile p.system.ordered p.system.cg p.system.cp p.system.cq p.smooth
    p.system.pg p.system.pp p.system.pq p.system.qa p.system.qb p.system.la p.system.lb
    (abs_pos.mpr p.kn) (fun _ hx => p.dshear (Ioo_subset_Icc_self hx))

theorem regular : RegularSphericalData (-1) 1 p.data := horizonData_regular p.axes

theorem vacuum : VacuumEquations p.Λ (-1) 1 p.data :=
  vacuum_of_flow (p.system.interior (sq_abs p.k)
    (om:=p.shear) (fun _ hx => p.dshear (Ioo_subset_Icc_self hx)))

theorem rotation (hx : x ∈ J) : PositiveTwist.twist p.data x = |p.k| := by
  have hg := (p.pg (Ioo_subset_Icc_self hx)).ne'
  have hp := (p.pp (Ioo_subset_Icc_self hx)).ne'
  change p.G x*(p.P x*deriv (fun t => p.P t*p.shear t) x-
    p.P x*p.shear x*deriv p.P x) = _
  rw [((dif p.system.cp hx).fun_mul (p.dshear (Ioo_subset_Icc_self hx))).deriv]
  field_simp
  ring

theorem det (hx : x ∈ I) : p.data.determinant x = p.Q x/p.G x :=
  horizonData_det _ _ _ _ (p.pp hx).ne'

theorem qeq : EqOn (PositiveReduction.Q p.data) p.Q I := by
  intro x hx
  rw [PositiveReduction.Q,p.det hx]
  exact mul_div_cancel₀ _ (p.pg hx).ne'

theorem original : Negative.System p.Λ p.c (|p.k|^2) (-1) 1 p.G p.P
    (PositiveReduction.Q p.data) := by
  obtain ⟨c,k,_,_,law,sys⟩ := Negative.necessary p.ads p.regular p.vacuum
  have hj : (0 : ℝ) ∈ J := by norm_num
  have e : PositiveReduction.Q p.data =ᶠ[𝓝 0] p.Q :=
    eventuallyEq_of_mem (Icc_mem_nhds hj.1 hj.2) (fun _ hx => p.qeq hx)
  have ce := (sys.acc 0 hj).unique ((p.system.acc 0 hj).congr_of_eventuallyEq e.deriv)
  change -2*c-6*p.Λ*p.G 0 = -2*p.c-6*p.Λ*p.G 0 at ce
  rw [show c = p.c by linarith,← law 0 hj,p.rotation hj] at sys
  exact sys

def frame : Norm.Frame p.Λ (-1) 1 p.data :=
  ⟨p.ads,p.regular,p.c,|p.k|,p.pc,(abs_pos.mpr p.kn).ne',fun _ hx => p.rotation hx,p.original⟩

#print axioms dshear
#print axioms regular
#print axioms vacuum
#print axioms rotation
#print axioms frame
end PC3461.Kerr.Horizon
end
