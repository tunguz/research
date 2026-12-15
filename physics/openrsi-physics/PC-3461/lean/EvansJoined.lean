import EvansDisplacementConstraints
import EvansCodazziExact
import EvansTransverseFlow

/-! Full-jet matching in one radial gauge. A smooth residual displacement
of the outer solution makes the two formulae agree at y=1. The outer
boundary condition belongs to the original outer representative. -/
open Set Filter Topology Matrix Finset
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans

theorem smooth_linear_system {n : ℕ} {V : ℝ → Fin n → ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) (Ioi 0))
    (hd : ∀ y : ℝ, 0 < y → ∀ i, HasDerivAt (fun t => V t i)
      ((M y *ᵥ V y) i / y) y) :
    ContDiffOn ℝ ∞ V (Ioi 0) := by
  have he := uniqueDiffOn_Ioi (0:ℝ)
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy => (hasDerivAt_pi.mpr (hd y hy)).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_pi]
    intro i
    rw [contDiffOn_succ_iff_derivWithin he]
    refine ⟨fun y hy => (hd y hy i).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have ha (j : Fin n) (_ : j ∈ Finset.univ) :
        ContDiffOn ℝ k (fun y => M y i j * V y j) (Ioi 0) :=
      (contDiffOn_infty.mp (hm i j) k).mul (contDiffOn_pi.mp ih j)
    apply ((ContDiffOn.sum ha).div contDiffOn_id (fun (y : ℝ) hy => (show (0:ℝ) < y from hy).ne')).congr
    exact fun y hy => (hd y hy i).hasDerivWithinAt.derivWithin (he _ hy)

theorem displacement_smooth (u : ℝ) (g : Amplitude) :
    ContDiffOn ℝ ∞ (displacement u g) (Ioi 0) :=
  smooth_linear_system (M := fun y => Symbol.L y u)
    (fun i j => radial_fraction_smooth u (Symbol.shiftLaw i j))
    (fun _ hy => displacement_deriv u g hy)

def shiftedOuter (s : Rate) (b g : Amplitude) (y : ℝ) : Jet :=
  -physicalSum .outer s b y - Symbol.G y (w s) *ᵥ displacement (w s) g y

theorem shiftedOuter_within (s : Rate) (b g : Amplitude) {y : ℝ} (hy : 1 ≤ y)
    (i : Fin 20) : HasDerivWithinAt (fun t => shiftedOuter s b g t i)
      ((∑ j, Symbol.coeff y (w s) i j * shiftedOuter s b g y j) / y) (Ici 1) y := by
  have hw : 0 < w s := by linarith [(Arb.w_bounds s).1]
  have hp := zero_lt_one.trans_le hy
  have hf := physicalSum_within .outer s b hy i
  have hg := Symbol.G_moving hw (g := displacement (w s) g) hp
    (displacement_deriv (w s) g hp) i
  refine (hf.neg.sub hg.hasDerivWithinAt).congr_deriv ?_
  simp only [shiftedOuter,Pi.sub_apply,Pi.neg_apply,mul_sub,mul_neg,sum_sub_distrib,
    sum_neg_distrib,sub_div,neg_div]

def joinedJet (s : Rate) (a b g : Amplitude) (y : ℝ) : Jet :=
  if y < 1 then physicalSum .inner s a y else shiftedOuter s b g y

variable {s : Rate} {a b g : Amplitude}
  (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
  {y : ℝ}

include hmatch

theorem joinedJet_inner (hy : y ≤ 1) :
    joinedJet s a b g y = physicalSum .inner s a y := by
  rcases hy.eq_or_lt with rfl|h
  · rw [joinedJet,ite_eq_right (lt_irrefl _),shiftedOuter,physicalSum_one,physicalSum_one,
      Symbol.G_one,displacement_one]
    rw [add_assoc] at hmatch
    rw [show (Pack.family Side.inner).output s *ᵥ a = _ from
      eq_neg_of_add_eq_zero_left hmatch]
    rw [neg_add,sub_eq_add_neg]
  · exact ite_eq_left h

theorem joinedJet_outer (hy : 1 ≤ y) :
    joinedJet s a b g y =
      -physicalSum .outer s b y - Symbol.G y (w s) *ᵥ displacement (w s) g y := by
  rcases hy.eq_or_lt with rfl|h
  · rw [joinedJet_inner hmatch le_rfl,physicalSum_one,physicalSum_one,Symbol.G_one,displacement_one]
    rw [add_assoc] at hmatch
    rw [show (Pack.family Side.inner).output s *ᵥ a = _ from
      eq_neg_of_add_eq_zero_left hmatch]
    rw [neg_add,sub_eq_add_neg]
  · exact ite_eq_right (not_lt_of_ge h.le)

theorem joinedJet_deriv (hy : 0 < y) (i : Fin 20) :
    HasDerivAt (fun t => joinedJet s a b g t i)
      ((∑ j, Symbol.coeff y (w s) i j * joinedJet s a b g y j) / y) y := by
  have hl (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      HasDerivWithinAt (fun t => joinedJet s a b g t i)
        ((∑ j, Symbol.coeff x (w s) i j * joinedJet s a b g x j) / x) (Ioc 0 1) x := by
    rw [joinedJet_inner hmatch hx.2]
    exact (physicalSum_within .inner s a hx i).congr
      (fun _ ht => congrFun (joinedJet_inner hmatch ht.2) i)
      (congrFun (joinedJet_inner hmatch hx.2) i)
  have hr (x : ℝ) (hx : 1 ≤ x) :
      HasDerivWithinAt (fun t => joinedJet s a b g t i)
        ((∑ j, Symbol.coeff x (w s) i j * joinedJet s a b g x j) / x) (Ici 1) x := by
    rw [joinedJet_outer hmatch hx]
    exact (shiftedOuter_within s b g hx i).congr
      (fun _ ht => congrFun (joinedJet_outer hmatch ht) i)
      (congrFun (joinedJet_outer hmatch hx) i)
  rcases lt_trichotomy y 1 with h|rfl|h
  · exact (hl y ⟨hy,h.le⟩).hasDerivAt (Ioc_mem_nhds hy h)
  · apply ((hl 1 ⟨hy,le_rfl⟩).union (hr 1 le_rfl)).hasDerivAt
    apply mem_of_superset (Ioi_mem_nhds hy)
    intro x hx
    rcases le_total x 1 with le|ge
    · exact Or.inl ⟨hx,le⟩
    · exact Or.inr ge
  · exact (hr y h.le).hasDerivAt (Ici_mem_nhds h)

theorem joinedJet_smooth : ContDiffOn ℝ ∞ (joinedJet s a b g) (Ioi 0) :=
  smooth_linear_system (M := fun y => Matrix.of (Symbol.coeff y (w s)))
    (radial_coeff_smooth _) (fun _ hy => joinedJet_deriv hmatch hy)

theorem joinedJet_constraints (hy : 0 < y) :
    Symbol.constraintMatrix y (w s) *ᵥ joinedJet s a b g y = 0 := by
  rcases le_total y 1 with h|h
  · rw [joinedJet_inner hmatch h]
    exact physicalSum_annihilates .inner s a (show y ∈ Ioc (0:ℝ) 1 from ⟨hy,h⟩)
  · have hw : 0 < w s := by linarith [(Arb.w_bounds s).1]
    rw [joinedJet_outer hmatch h,mulVec_sub,mulVec_neg,mulVec_mulVec,
      Symbol.gauge_constraints hy hw,zero_mulVec,sub_zero]
    rw [physicalSum_annihilates .outer s b (show y ∈ Ici (1:ℝ) from h),neg_zero]

#print axioms displacement_smooth
#print axioms joinedJet_inner
#print axioms joinedJet_outer
#print axioms joinedJet_deriv
#print axioms joinedJet_smooth
#print axioms joinedJet_constraints
end PC3461.Evans
