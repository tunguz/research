import PolarClosure

/- The smooth-even lemma at a rotation axis. A signed geodesic
radius is squared before passing to an ordinary boundary coordinate.
There is no analyticity assumption on the initial data. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Polar

structure EvenRay (R : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball R)
  parity : ∀ x ∈ ball R, f (-x) = f x

structure OddRay (R : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball R)
  parity : ∀ x ∈ ball R, f (-x) = -f x

variable {R r x : ℝ} {f g : ℝ → ℝ}
theorem zero_in (hr : 0 < R) : (0:ℝ) ∈ ball R := ⟨neg_lt_zero.mpr hr,hr⟩

theorem inward (hx : x ∈ ball R) : -x ∈ ball R :=
  ⟨neg_lt_neg hx.2,by linarith [hx.1]⟩

theorem OddRay.zero (h : OddRay R f) (hr : 0 < R) : f 0 = 0 := by
  have e := h.parity 0 (zero_in hr)
  rw [neg_zero] at e
  linarith

theorem factor (f : ℝ → ℝ) (x : ℝ) : x*dslope f 0 x = f x-f 0 := by
  simpa only [smul_eq_mul,sub_zero] using sub_smul_dslope f 0 x

theorem OddRay.divide (h : OddRay R f) : EvenRay R (dslope f 0) := by
  refine ⟨slope_smooth h.smooth,fun x hx => ?_⟩
  by_cases e : x = 0
  · simp [e]
  have h0 := h.zero (by linarith [hx.1,hx.2])
  have k := factor f (-x)
  rw [h.parity x hx,h0,sub_zero,neg_mul,neg_inj] at k
  exact mul_left_cancel₀ e (k.trans (by rw [factor,h0,sub_zero]))

theorem EvenRay.divide (h : EvenRay R f) : OddRay R (dslope f 0) := by
  refine ⟨slope_smooth h.smooth,fun x hx => ?_⟩
  by_cases e : x = 0
  · subst x
    rw [dslope_same,neg_zero]
    have m := diff h.smooth hx
    have mn := m.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
    have v : HasDerivAt f (deriv f 0 * -1) 0 := by
      apply mn.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h.parity y hy).symm
    simpa using m.unique v
  have k := factor f (-x)
  rw [h.parity x hx,← factor,neg_mul] at k
  apply mul_left_cancel₀ e
  rw [mul_neg]
  exact (neg_eq_iff_eq_neg.mp k)

theorem EvenRay.derivative (h : EvenRay R f) : OddRay R (deriv f) := by
  refine ⟨deriv_smooth h.smooth,fun x hx => ?_⟩
  have m := (diff h.smooth (inward hx)).comp x (hasDerivAt_id' x).neg
  have k : HasDerivAt f (deriv f (-x) * -1) x := by
    apply m.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h.parity y hy).symm
  linarith [k.unique (diff h.smooth hx)]

theorem EvenRay.mul (h : EvenRay R f) (k : EvenRay R g) :
    EvenRay R (fun x => f x*g x) :=
  ⟨h.smooth.mul k.smooth,fun x hx => by rw [h.parity x hx,k.parity x hx]⟩

theorem EvenRay.sub (h : EvenRay R f) (k : EvenRay R g) :
    EvenRay R (fun x => f x-g x) :=
  ⟨h.smooth.sub k.smooth,fun x hx => by rw [h.parity x hx,k.parity x hx]⟩

theorem EvenRay.restrict (h : EvenRay R f) (h' : r ≤ R) : EvenRay r f := by
  have inc : ball r ⊆ ball R := Ioo_subset_Ioo (neg_le_neg h') h'
  exact ⟨h.smooth.mono inc,fun x hx => h.parity x (inc hx)⟩

def step (f : ℝ → ℝ) (x : ℝ) := dslope (deriv f) 0 x/2
def half (f : ℝ → ℝ) (x : ℝ) := f (Real.sqrt x)

theorem EvenRay.step (h : EvenRay R f) : EvenRay R (Polar.step f) := by
  have k := h.derivative.divide
  refine ⟨k.smooth.div_const 2,?_⟩
  intro x hx
  rw [Polar.step,Polar.step,k.parity x hx]

theorem root_in (hr : 0<r) (hR : r<R) (hx : x ∈ Icc 0 (r^2)) :
    Real.sqrt x ∈ ball R :=
  ⟨by linarith [Real.sqrt_nonneg x],(Real.sqrt_le_iff.mpr ⟨hr.le,hx.2⟩).trans_lt hR⟩

theorem EvenRay.cont (h : EvenRay R f) (hr : 0<r) (hR : r<R) :
    ContinuousOn (half f) (Icc 0 (r^2)) :=
  h.smooth.continuousOn.comp Real.continuous_sqrt.continuousOn (fun _ => root_in hr hR)

theorem EvenRay.rate (h : EvenRay R f) (hr : 0<r) (hR : r<R) (hx : x ∈ Icc 0 (r^2)) :
    HasDerivWithinAt (half f) (half (Polar.step f) x) (Icc 0 (r^2)) x := by
  refine extend (sq_pos_of_pos hr) (h.cont hr hR) (h.step.cont hr hR) ?_ x hx
  intro t ht
  have m := diff h.smooth (root_in hr hR (Ioo_subset_Icc_self ht))
  have n := Real.sqrt_pos.mpr ht.1
  apply (m.comp t (Real.hasDerivAt_sqrt ht.1.ne')).congr_deriv
  rw [half,Polar.step]
  have e := factor (deriv f) (Real.sqrt t)
  rw [h.derivative.zero (hr.trans hR),sub_zero] at e
  field_simp
  linarith

theorem EvenRay.descend (h : EvenRay R f) (hr : 0<r) (hR : r<R) :
    ContDiffOn ℝ ∞ (half f) (Icc 0 (r^2)) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact h.cont hr hR
  | succ n ih =>
    have u := uniqueDiffOn_Icc (sq_pos_of_pos hr)
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin u]
    exact ⟨fun _ hx => (h.rate hr hR hx).differentiableWithinAt,by simp,
      (ih h.step).congr fun _ hx => (h.rate hr hR hx).derivWithin (u _ hx)⟩

#print axioms OddRay.divide
#print axioms EvenRay.divide
#print axioms EvenRay.derivative
#print axioms EvenRay.rate
#print axioms EvenRay.descend
end PC3461.Polar
end
