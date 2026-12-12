import OrderAxes

/- The equation QW'+3Q'W=-10 G'' extends continuously to both
axes. This excludes endpoint zeros of the mode whenever the profile is
not affine. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open scoped ContDiff

def mode (u : Root) (x : ℝ) := jet 3 u x / warp u x
def moment (u : Root) (x : ℝ) := area u x ^ 3 * mode u x

variable (u : Root) {x : ℝ}

theorem pg (hx : x ∈ segment u) : 0<warp u x := (prof u).sys.pg _ hx
theorem pq (hx : x ∈ Ioo 0 (extent u)) : 0<area u x := (prof u).sys.pq _ hx
theorem smooth_g : ContDiffOn ℝ ∞ (warp u) (segment u) := (prof u).sys.cg
theorem smooth_q : ContDiffOn ℝ ∞ (area u) (segment u) := (prof u).sys.cq

theorem smooth_mode : ContDiffOn ℝ ∞ (mode u) (segment u) :=
  (jet_smooth u 3).div (smooth_g u) (fun _ hx => (pg u hx).ne')

theorem dMoment (hx : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (moment u) (-10 * area u x ^ 2 * jet 2 u x) x := by
  obtain ⟨d,v,y,e,_,j,_⟩ := realize (prof u).sys (twist u)
  have h := PositiveReduction.flux v y x hx
  rw [e,j (Ioo_subset_Icc_self hx)] at h
  rw [jet_eq u _ hx]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold area warp; ring
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  simp only [moment,mode,jet_eq u 3 hz,j (Ioo_subset_Icc_self hz),warp,area,mul_div_assoc]

theorem balance :
    EqOn (fun t => area u t * derivWithin (mode u) (segment u) t +
      3*derivWithin (area u) (segment u) t * mode u t) (fun t => -10*jet 2 u t) (segment u) := by
  have r := uniqueDiffOn_Icc (pos u)
  have q := smooth_q u
  have m := smooth_mode u
  have cd := (q.derivWithin r (m := ∞) (by simp)).continuousOn
  have cm := (m.derivWithin r (m := ∞) (by simp)).continuousOn
  have e : EqOn (fun t => area u t * derivWithin (mode u) (segment u) t +
      3*derivWithin (area u) (segment u) t * mode u t) (fun t => -10*jet 2 u t) (Ioo 0 (extent u)) := by
    intro y hy
    have k : segment u ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    have i := Ioo_subset_Icc_self hy
    have a := (q.differentiableOn (by simp) _ i).hasDerivWithinAt.hasDerivAt k
    have b := (m.differentiableOn (by simp) _ i).hasDerivWithinAt.hasDerivAt k
    have c := (dMoment u hy).unique ((a.fun_pow 3).fun_mul b)
    apply mul_left_cancel₀ (pow_ne_zero 2 (pq u hy).ne')
    norm_num at c
    linear_combination -c
  exact e.of_subset_closure ((q.continuousOn.mul cm).add
    ((continuousOn_const.mul cd).mul m.continuousOn))
    (continuousOn_const.mul (jet_smooth u 2).continuousOn) Ioo_subset_Icc_self
    (by rw [closure_Ioo (pos u).ne]; exact Subset.rfl)

theorem axes {u : Root} (h : nonlinear u) : jet 3 u 0 ≠ 0 ∧ jet 3 u (extent u) ≠ 0 := by
  have f (x : ℝ) (m : x ∈ segment u) (q : area u x=0) (b : jet 2 u x ≠ 0) :
      jet 3 u x ≠ 0 := by
    intro d
    have j := balance u m
    simp only [mode,d,zero_div,q,zero_mul,mul_zero,add_zero] at j
    exact b (by linarith)
  exact ⟨f 0 (left_mem_Icc.mpr (pos u).le) (prof u).sys.qa (bend h),
    f _ (right_mem_Icc.mpr (pos u).le) (prof u).sys.qb (far_bend h)⟩

#print axioms balance
#print axioms axes
end PC3461.Nodal
end
