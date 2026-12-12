import NegativeOrder
import BifurcationLocal

/- Each signed half of the analytic bifurcation chart maps to the same side of the shooting defect in the ordered global catalog. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


open Bifurcation Match Metric

variable {X Y Z : Point} {i : Prop} {b t : ℝ} {B : ℝ × ℝ → ℝ} {n : ℕ}

def affineMode (n : ℕ) : Set Point :=
  {X | X.onKerr ∧ Nodal.Resonant (shooting X) n}

def side (i : Prop) : Set Point := {X | X ∈ otherSet ∧ (X.above ↔ i)}

def half (i : Prop) : Set (ℝ × ℝ) := {y | y.2 ≠ 0 ∧ (0<y.2 ↔ i)}

theorem half_convex (i : Prop) : Convex ℝ (half i) := by
  have m := (LinearMap.snd ℝ ℝ ℝ).isLinear
  by_cases p : i
  · have e : half i = {y : ℝ × ℝ | 0<y.2} := by
      ext y
      simp only [half,mem_ofPred,p,iff_true]
      exact ⟨And.right,fun h => ⟨h.ne',h⟩⟩
    rw [e]
    exact convex_halfSpace_gt m 0
  have e : half i = {y : ℝ × ℝ | y.2<0} := by
    ext y
    simp only [half,mem_ofPred,p,iff_false,not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1,fun h => ⟨h.ne,h.le⟩⟩
  rw [e]
  exact convex_halfSpace_lt m 0

theorem half_closure (i : Prop) (t : ℝ) : (t, (0:ℝ)) ∈ closure (half i) := by
  apply Metric.mem_closure_iff.mpr
  intro ε e
  by_cases p : i
  · have k : 0<ε/2 := half_pos e
    exact ⟨(t,ε/2),⟨k.ne',iff_of_true k p⟩,
      by simp [Prod.dist_eq,Real.dist_eq,abs_of_pos k]; linarith⟩
  have k : -(ε/2)<0 := by linarith
  exact ⟨(t,-(ε/2)),⟨k.ne,iff_of_false (not_lt.mpr k.le) p⟩,
    by simp [Prod.dist_eq,Real.dist_eq,abs_of_pos (half_pos e)]; linarith⟩

def plot (X : Point) (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : Point := by
  classical
  exact if h : Bifurcation.family B y ∈ roots then shooting.symm ⟨_,h⟩ else X

theorem plot_val {y : ℝ × ℝ} (h : Bifurcation.family B y ∈ roots) (X : Point) :
    (shooting (plot X B y)).val = Bifurcation.family B y := by
  unfold plot
  rw [dite_eq_left h,Homeomorph.apply_symm_apply]

theorem plot_eq {y : ℝ × ℝ} (h : (shooting Y).val=Bifurcation.family B y) (X : Point) :
    plot X B y=Y := by
  have r : Bifurcation.family B y ∈ roots := h ▸ (shooting Y).property
  exact shooting.injective (Subtype.ext ((plot_val r X).trans h.symm))

theorem in_side : X ∈ side i ↔ (coords (shooting X).val).2 ∈ half i := by
  change Nodal.nonlinear (shooting X) ∧ (X.above ↔ i) ↔
    Nodal.defect (shooting X) ≠ 0 ∧ (X.above ↔ i)
  exact and_congr_left' (by simp [Nodal.nonlinear,Nodal.defect,sub_eq_zero])

theorem plot_near (h : Branch (shooting X) n b t B) (i : Prop) :
    ∀ᶠ y in 𝓝 (t,(0:ℝ)), ContinuousAt (plot X B) y ∧
      (y ∈ half i → plot X B y ∈ side i ∧ (plot X B y).order=n) := by
  have v := h.toSheet.data.2.2
  filter_upwards [h.parametrization.1.eventually_analyticAt,v.eventually_nhds,h.solutions]
    with y a p f
  constructor
  · rw [shooting.isInducing.continuousAt_iff,
      (Topology.IsInducing.subtypeVal (t:=roots)).continuousAt_iff]
    apply a.continuousAt.congr_of_eventuallyEq
    filter_upwards [p] with z j
    exact plot_val j.1 X
  intro hy
  obtain ⟨l,r,d,_,_,_,g,_⟩ := f
  have e := plot_val (B:=B) (y:=y) p.self_of_nhds.1 X
  rw [in_side,e,l]
  exact ⟨hy,show Nodal.order (shooting (plot X B y))=n by
    rw [show shooting (plot X B y)=r from Subtype.ext (e.trans d.symm)]
    exact g hy.1⟩

theorem plot_inverse (h : Branch (shooting X) n b t B) {d : ℝ} (hd : 0<d) :
    ∀ᶠ Y in 𝓝 X, Y ∈ otherSet →
      (coords (shooting Y).val).2 ∈ ball (t,(0:ℝ)) d ∧
      plot X B (coords (shooting Y).val).2 = Y := by
  have c : Continuous (fun Y => (shooting Y).val) :=
    continuous_subtype_val.comp shooting.continuous
  have a := (continuous_snd.continuousAt.comp h.inverse.1.continuousAt).tendsto
  simp only [Function.comp_apply,h.inverse.2] at a
  filter_upwards [(c.tendsto X).eventually h.original,
    (c.tendsto X).eventually (a.eventually (ball_mem_nhds (t,(0:ℝ)) hd))] with Y j w
  intro p
  refine ⟨w,plot_eq ?_ _⟩
  let z := (shooting Y).val
  have v := (j.2.mp (shooting Y).property).resolve_left
    (show Nodal.defect (shooting Y) ≠ 0 from sub_ne_zero.mpr p)
  exact j.1.symm.trans (congrArg (fun b => param b (coords z).2.1 (coords z).2.2) v)


#print axioms half_convex
#print axioms half_closure
#print axioms plot_val
#print axioms plot_eq
#print axioms in_side
#print axioms plot_near
#print axioms plot_inverse
end PC3461.Catalog
end
