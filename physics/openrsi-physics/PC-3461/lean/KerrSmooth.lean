import KerrPullback

/- Analytic regularization jointly in the dilation parameter, the
point and the tangent vector on each regular polar chart. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry
variable (p : Horizon)
abbrev State := ℝ × E × E

def extended (a : State) :=
  if a.1 = 0 then Norm.metric p.data p.c a.2.1 a.2.2 a.2.2
  else ambient p (scale p a.1 a.2.1) (D (scale p a.1) a.2.1 a.2.2)

namespace Smooth
def polar (a : State) := ξ a.2.1
def T (a : State) := p.square (r a.2.1) a.1
def L (a : State) := p.linTerm (r a.2.1) a.1
def B (a : State) := p.basis (angles a.2.2)
def C (a : State) := p.corrected (r a.2.1) (v a.2.2) (B p a) a.1
def chart (a : State) :=
  p.regularized (polar a) (r a.2.1) (v a.2.2) (r a.2.2) (ξ a.2.2) (B p a) a.1

variable {a : State}

theorem x_preserved : ContDiffAt ℝ ω polar a := by unfold polar; fun_prop
theorem r_preserved : ContDiffAt ℝ ω (T p) a := by unfold T Horizon.square; fun_prop
theorem l_preserved : ContDiffAt ℝ ω (L p) a := by unfold L Horizon.linTerm; fun_prop

theorem angles_smooth (i : Fin 2) : ContDiffAt ℝ ω (fun z => B p z i) a := by
  let h := p.basis.toLinearMap.toContinuousLinearMap.comp angles
  change ContDiffAt ℝ ω (fun z : State => h z.2.2 i) a
  exact (contDiffAt_pi.mp (show ContDiffAt ℝ ω (fun z : State => h z.2.2) a by fun_prop)) i

theorem corrected (ht : 0 < T p a) (i : Fin 2) : ContDiffAt ℝ ω (fun z => C p z i) a := by
  have d : ContDiffAt ℝ ω (fun z => p.gradient (T p z) i) a := by
    have h := r_preserved p (a:=a)
    have ha : ContDiffAt ℝ ω (fun z => p.A₀ (T p z)) a := by unfold Horizon.A₀; fun_prop
    have hb : ContDiffAt ℝ ω (fun z => p.B₀ (T p z)) a := by unfold Horizon.B₀; fun_prop
    fin_cases i <;> simp [Horizon.gradient]
    · exact contDiffAt_const.div (contDiffAt_const.mul ha) (mul_pos p.pA (p.pA₀ ht)).ne'
    exact contDiffAt_const.div (contDiffAt_const.mul hb) (mul_pos p.pB (p.pB₀ ht)).ne'
  change ContDiffAt ℝ ω (fun z => B p z i + L p z*v z.2.2*p.gradient (T p z) i) a
  exact (angles_smooth p i).add (((l_preserved p).mul (by fun_prop)).mul d)

theorem regular (hx : polar a ∈ J) (ht : 0 < T p a) : ContDiffAt ℝ ω (chart p) a := by
  have hi := Ioo_subset_Icc_self hx
  have hC := p.pC.ne'
  have hD := p.pD.ne'
  have hΔ := (p.pΔ hi).ne'
  have hxx : 4*(1-(polar a)^2) ≠ 0 := by
    have h : (polar a)^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
    exact mul_ne_zero (by norm_num) (sub_pos.mpr h).ne'
  have hu := (p.pU₀ hi ht).ne'
  have hA := (p.pA₀ ht).ne'
  have hB := (p.pB₀ ht).ne'
  have hab := mul_ne_zero hA hB
  have hF := (p.pf₀ ht).ne'
  have h := r_preserved p (a:=a)
  have k := l_preserved p (a:=a)
  have q := x_preserved (a:=a)
  have ha : ContDiffAt ℝ ω (fun z => p.A₀ (T p z)) a := by unfold Horizon.A₀; fun_prop
  have hb : ContDiffAt ℝ ω (fun z => p.B₀ (T p z)) a := by unfold Horizon.B₀; fun_prop
  have hf : ContDiffAt ℝ ω (fun z => p.f₀ (T p z)) a := by unfold Horizon.f₀; fun_prop
  have hz : ContDiffAt ℝ ω (fun w => z (polar w)) a := by unfold z; fun_prop
  have hy : ContDiffAt ℝ ω (fun w => y (polar w)) a := by unfold y; fun_prop
  have hd : ContDiffAt ℝ ω (fun w => p.Δ (polar w)) a := by unfold Horizon.Δ Horizon.U; fun_prop
  have h₁ := corrected p ht 0
  have h₂ := corrected p ht 1
  have d : ContDiffAt ℝ ω (fun w => p.diag (polar w) (T p w) (C p w) (C p w)) a := by
    unfold Horizon.diag
    fun_prop (disch := assumption)
  have j : ContDiffAt ℝ ω (fun w => p.one (polar w) (C p w)) a := by
    unfold Horizon.one
    fun_prop (disch := assumption)
  have u : ContDiffAt ℝ ω (fun w => p.U₀ (polar w) (T p w)) a := by unfold Horizon.U₀; fun_prop
  have f : ContDiffAt ℝ ω (fun w => p.F (polar w) (T p w)) a := by
    unfold Horizon.F
    fun_prop (disch := assumption)
  have e : ContDiffAt ℝ ω (fun w => p.E₀ (T p w)) a := by unfold Horizon.E₀; fun_prop
  have i : ContDiffAt ℝ ω (fun w => p.χ (polar w) (T p w)) a := by
    unfold Horizon.χ
    fun_prop (disch := assumption)
  unfold chart Horizon.regularized
  dsimp only
  change ContDiffAt ℝ ω (fun w =>
    p.F (polar w) (T p w)*(w.1*r w.2.2)^2+
      p.U₀ (polar w) (T p w)/p.Δ (polar w)/(4*(1-(polar w)^2))*(ξ w.2.2)^2+
      p.diag (polar w) (T p w) (C p w) (C p w) +
      p.mass/p.U₀ (polar w) (T p w)*(p.F (polar w) (T p w)*(w.1*r w.2.2)-
        p.one (polar w) (C p w))^2+
      2*(p.mass/p.U₀ (polar w) (T p w))*p.χ (polar w) (T p w)*p.F (polar w) (T p w)*v w.2.2*r w.2.2-
      (L p w)^2*(p.E₀ (T p w)/(p.A₀ (T p w)*p.B₀ (T p w)))*
        (p.χ (polar w) (T p w)*(v w.2.2)^2-2*v w.2.2*w.1*p.one (polar w) (C p w))) a
  fun_prop (disch := assumption)

theorem agree (hx : polar a ∈ J) (ht : 0 < T p a) : extended p a = chart p a := by
  rcases a with ⟨ε,x,t⟩
  change ξ x ∈ J at hx
  unfold extended chart
  dsimp only
  split
  · next e =>
      subst ε
      rw [polar,p.at_zero (Ioo_subset_Icc_self hx)]
      exact (p.metric hx t).symm
  next ne =>
    rw [pullback_eq]
    exact p.cancel (Ioo_subset_Icc_self hx) _ _ _ _ _ ne ht
end Smooth

open Smooth
theorem analytic {x : E} (hx : ξ x ∈ J) (t : E) : AnalyticAt ℝ (extended p) (0,x,t) := by
  have hp : 0 < T p (0,x,t) := by
    change 0 < p.square (r x) 0
    rw [p.square_zero]
    exact p.pR
  have h : polar (0,x,t) ∈ J := hx
  apply ContDiffAt.analyticAt
  apply (regular p h hp).congr_of_eventuallyEq
  filter_upwards [x_preserved.continuousAt.eventually (isOpen_Ioo.eventually_mem h),
    (r_preserved p).continuousAt.eventually (isOpen_Ioi.eventually_mem hp)] with w hw he
  exact agree p hw he

#print axioms Smooth.regular
#print axioms Smooth.agree
#print axioms analytic
end PC3461.Kerr
end
