import PolarClock

/- The volume derivative preserves smoothness and evenness on
each signed ray. Both quotients by the vanishing orbit volume
are evaluated through smooth divided differences. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Polar
variable {R : ℝ} {f F : ℝ → ℝ}

theorem EvenRay.congr (h : EvenRay R f) (e : EqOn F f (ball R)) :
    EvenRay R F :=
  ⟨h.smooth.congr e,fun x hx => by rw [e (inward hx),e hx,h.parity x hx]⟩
theorem EvenRay.at_abs (h : EvenRay R f) {t : ℝ} (ht : t ∈ ball R) : f |t| = f t := by
  rcases le_total 0 t with k|k
  · rw [abs_of_nonneg k]
  rw [abs_of_nonpos k,h.parity t ht]

namespace Raw
variable {k : Raw} {s t : ℝ}

namespace Axis
variable (a : k.Axis s)

def ratio (f : ℝ → ℝ) (t : ℝ) := dslope f 0 t/Real.sqrt (a.D t)
def slope (f : ℝ → ℝ) (t : ℝ) := s*a.ratio (deriv (k.reflect s f)) t

theorem ratio_even (h : OddRay a.R f) : EvenRay a.R (a.ratio f) := by
  have q := h.divide
  refine ⟨q.smooth.div (a.D_even.smooth.sqrt (fun _ hx => (a.D_pos _ hx).ne'))
    (fun _ hx => (Real.sqrt_pos.mpr (a.D_pos _ hx)).ne'),?_⟩
  intro x hx
  rw [ratio,ratio,q.parity x hx,a.D_even.parity x hx]

theorem ratio_at (h : OddRay a.R f) (ht : t ∈ Ioo 0 a.R) :
    a.ratio f t = f t/k.density (k.ray s t) := by
  rw [ratio,a.volume_rate (Ioo_subset_Ico_self ht),← div_div,
    show f t/t = dslope f 0 t by
      rw [div_eq_iff ht.1.ne',mul_comm,factor,h.zero a.pos,sub_zero]]

theorem slope_even (h : EvenRay a.R (k.reflect s f)) : EvenRay a.R (a.slope f) := by
  have q := a.ratio_even h.derivative
  exact ⟨contDiffOn_const.mul q.smooth,fun t ht => by rw [slope,slope,q.parity t ht]⟩

theorem slope_at (h : EvenRay a.R (k.reflect s f)) (ht : t ∈ Ioo 0 a.R)
    (hf : DifferentiableAt ℝ f (k.ray s t)) :
    a.slope f t = deriv f (k.ray s t)/k.density (k.ray s t) := by
  have dd : deriv (k.reflect s f) t = deriv f (k.ray s t)*s := by
    apply HasDerivAt.deriv
    apply (hf.hasDerivAt.comp t (dRay k s t)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with y hy
    exact congrArg (fun u => f (k.ray s u)) (abs_of_pos hy)
  rw [slope,a.ratio_at h.derivative ht,dd,← mul_div_assoc,mul_left_comm,← sq,a.sign,mul_one]

theorem radial_even : EvenRay a.R (a.ratio a.h) := a.ratio_even a.odd
theorem radial_at (ht : t ∈ Ioo 0 a.R) :
    a.ratio a.h t = k.radial (k.ray s t)/k.density (k.ray s t) := by
  rw [a.ratio_at a.odd ht,a.radial t (Ioo_subset_Ico_self ht)]
end Axis

namespace Geometry
variable (g : k.Geometry)

def fill (f : ℝ → ℝ) (l r t : ℝ) := if t=0 then l else if t=k.L then r else f t

theorem fill_good {l r : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo 0 k.L))
    (hl : EvenRay g.left.R l) (hr : EvenRay g.right.R r)
    (el : ∀ t ∈ Ioo 0 g.left.R, l t = f (k.ray 1 t))
    (er : ∀ t ∈ Ioo 0 g.right.R, r t = f (k.ray (-1) t)) :
    g.Good (fill (k:=k) f (l 0) (r 0)) := by
  refine ⟨hf.congr (fun t ht => by simp [fill,ht.1.ne',ht.2.ne]),hl.congr ?_,hr.congr ?_⟩
  · intro t ht
    rw [reflect,← hl.at_abs ht]
    rcases (abs_nonneg t).eq_or_lt with e|e
    · rw [← e]; simp [fill]
    have p := (abs_lt.mpr ht).trans g.left.small
    rw [el _ ⟨e,abs_lt.mpr ht⟩,ray_left,fill,ite_eq_right e.ne',ite_eq_right p.ne]
  intro t ht
  rw [reflect,← hr.at_abs ht]
  rcases (abs_nonneg t).eq_or_lt with e|e
  · rw [← e]; simp [fill,g.length.ne']
  have m := g.right.interior (show |t| ∈ Ioo 0 g.right.R from ⟨e,abs_lt.mpr ht⟩)
  rw [er _ ⟨e,abs_lt.mpr ht⟩,fill,ite_eq_right m.1.ne',ite_eq_right m.2.ne]

def rate (f : ℝ → ℝ) := fill (k:=k) (fun t => deriv f t/k.density t)
  (g.left.slope f 0) (g.right.slope f 0)
def normal := fill (k:=k) (fun t => k.radial t/k.density t)
  (g.left.ratio g.left.h 0) (g.right.ratio g.right.h 0)

theorem normal_good : g.Good g.normal :=
  g.fill_good (g.smoothH.div g.density_smooth (fun _ ht => (g.positive_density ht).ne'))
    g.left.radial_even g.right.radial_even (fun _ => g.left.radial_at) (fun _ => g.right.radial_at)

theorem normal_at (ht : t ∈ Ioo 0 k.L) : g.normal t = k.radial t/k.density t := by
  simp [normal,fill,ht.1.ne',ht.2.ne]

variable {g}
theorem Good.rate (h : g.Good f) : g.Good (g.rate f) := by
  have d := h.smooth.differentiableOn (by simp)
  refine g.fill_good ((h.smooth.deriv_of_isOpen isOpen_Ioo (by simp)).div g.density_smooth
    (fun _ ht => (g.positive_density ht).ne')) (g.left.slope_even h.left)
    (g.right.slope_even h.right) ?_ ?_
  · intro t ht
    exact g.left.slope_at h.left ht ((d _ (g.left.interior ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (g.left.interior ht)))
  intro t ht
  exact g.right.slope_at h.right ht ((d _ (g.right.interior ht)).differentiableAt
    (isOpen_Ioo.mem_nhds (g.right.interior ht)))

theorem Good.dr (h : g.Good f) {x : ℝ} (hx : x ∈ Icc 0 k.b) :
    HasDerivWithinAt (f ∘ k.distance) ((g.rate f ∘ k.distance) x) (Icc 0 k.b) x := by
  refine extend g.ordered h.volume_cont h.rate.volume_cont ?_ x hx
  intro t ht
  simp only [Function.comp_apply,Geometry.rate,fill,ite_eq_right (g.inside ht).1.ne',
    ite_eq_right (g.inside ht).2.ne]
  exact h.change ht

theorem Good.descend (h : g.Good f) : ContDiffOn ℝ ∞ (f ∘ k.distance) (Icc 0 k.b) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact h.volume_cont
  | succ n ih =>
    have u := uniqueDiffOn_Icc g.ordered
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin u]
    exact ⟨fun _ hx => (h.dr hx).differentiableWithinAt,by simp,
      (ih h.rate).congr fun _ hx => (h.dr hx).derivWithin (u _ hx)⟩

#print axioms normal_good
#print axioms Good.rate
#print axioms Good.dr
#print axioms Good.descend
end Geometry
end Raw
end PC3461.Polar
end
