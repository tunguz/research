import OrderJet

/- The polynomial affine test detects either axis. In particular the
second derivative never vanishes at either endpoint off that locus. -/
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

def nonlinear (u : Root) := u.val.2.2 ≠ 4*u.val.1*u.val.2.1*(1-u.val.1)*(u.val.2.1-u.val.1)

variable {u : Root}

theorem bend (h : nonlinear u) : jet 2 u 0 ≠ 0 := by
  intro z
  have k := (NegativeJet.second_zero_iff (prof u).sys (prof u).slope).mp
    (by simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using! z)
  rw [(prof u).first,(prof u).second] at k
  exact h k

theorem reflect_second (u : Root) :
    derivWithin (derivWithin (fun t => warp u (0+extent u-t)) (segment u))
      (segment u) 0=jet 2 u (extent u) := by
  let φ := fun t => 0+extent u-t
  have d (x : ℝ) : HasDerivAt φ (-1) x := (hasDerivAt_id' x).const_sub _
  have m : MapsTo φ (segment u) (segment u) := by
    intro x hx
    change 0≤0+extent u-x ∧ 0+extent u-x≤extent u
    constructor <;> linarith [hx.1,hx.2]
  have z := left_mem_Icc.mpr (pos u).le
  have unique := uniqueDiffOn_Icc (pos u)
  have comp (f : ℝ → ℝ) (s : ContDiffOn ℝ ∞ f (segment u)) (x : ℝ) (hx : x∈segment u) :
      HasDerivWithinAt (fun t => f (φ t)) (-derivWithin f (segment u) (φ x)) (segment u) x := by
    have k := (s.differentiableOn (by simp) _ (m hx)).hasDerivWithinAt
    simpa only [mul_neg_one] using! k.comp x (d x).hasDerivWithinAt m
  have e : EqOn (derivWithin (warp u ∘ φ) (segment u)) (fun x => -jet 1 u (φ x)) (segment u) := by
    intro x hx
    simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using!
      (comp _ (prof u).sys.cg x hx).derivWithin (unique x hx)
  rw [show (fun t => warp u (0+extent u-t)) = warp u ∘ φ from rfl,derivWithin_congr e (e z)]
  have q := (comp _ (jet_smooth u 1) _ z).fun_neg.derivWithin (unique 0 z)
  simpa only [neg_neg,φ,zero_add,sub_zero,jet,iteratedDerivWithin_succ] using q

theorem far_bend (h : nonlinear u) : jet 2 u (extent u) ≠ 0 := by
  intro z
  have b : System (-1) 1 u.val.2.2 0 (extent u) (warp u) (prof u).p (area u) := (prof u).sys
  obtain ⟨d,v,y,e,_⟩ := realize (NegativeReversal.reflect b).1 (twist u)
  obtain ⟨m,s,f⟩ := (NegativeAffine.affine_iff v y).mpr (by rw [e]; exact (reflect_second u).trans z)
  have l : ∃ m s : ℝ, EqOn (warp u) (fun t => m+s*t) (segment u) := by
    refine ⟨m+s*extent u,-s,?_⟩
    intro x hx
    have j : extent u-x ∈ segment u := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
    have q := f j
    simp only [e,zero_add,sub_sub_cancel] at q
    linarith
  obtain ⟨d',v',y',e',_⟩ := realize b (twist u)
  have p := (NegativeAffine.affine_iff v' y').mp (by rw [e']; exact l)
  rw [e'] at p
  exact bend h (by simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using! p)

#print axioms bend
#print axioms far_bend
end PC3461.Nodal
end
