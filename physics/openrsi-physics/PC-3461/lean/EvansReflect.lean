import EvansReflectPull

/-! Dirichlet reflectivity. The entire pulled back pencil, in the
representative equal to the prescribed outer solution on y ≥ 2, has
a smooth even extension. The conformal source is fixed and the
variation has an explicit smooth factor after division by ρ⁴. -/
open Set Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol

def extension (s : Rate) (a : Amplitude) (ε : ℝ) (x : Coord) (i j : Idx) :=
  base x i j + ε * (x 4)^4 * coefficient s a x i j

def flip (x : Coord) : Coord := Function.update x 4 (-x 4)

theorem smooth_base (i j : Idx) : ContDiffOn ℝ ∞ (fun x => base x i j) strip := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [base,block,Fin.lastCases_last,Fin.lastCases_castSucc]
  · exact smooth_normal.comp (contDiffOn_apply ℝ (fun _ => ℝ) 4 strip) (fun _ h => h.1)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact smooth_tangential _ _

theorem smooth_coefficient (s : Rate) (a : Amplitude) (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => coefficient s a x i j) strip := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [coefficient,block,Fin.lastCases_last,Fin.lastCases_castSucc]
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (smooth_stress s a _ _).neg

theorem smooth_extension (s : Rate) (a : Amplitude) (ε : ℝ) (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => extension s a ε x i j) strip :=
  (smooth_base i j).add (ContDiffOn.mul (by fun_prop) (smooth_coefficient s a i j))

theorem extension_even (s : Rate) (a : Amplitude) (ε : ℝ) (x : Coord) :
    extension s a ε (flip x) = extension s a ε x := by
  have he : modes s a (-(x 4)) = modes s a (x 4) := by funext i; simp [modes,data_even]
  funext i j
  simp [extension,coefficient,stress,frame,base,tangential,normal,t,flip,he,show (-(x 4))^4 = (x 4)^4 by ring]

theorem fixed_source (s : Rate) (a : Amplitude) (ε : ℝ) (x : Coord) (hr : x 4 = 0) :
    extension s a ε x = block (Geometry.metric 1 (x 2)) 1 := by
  funext i j
  simp [extension,base,tangential,normal,t,hr]

theorem modes_zero (s : Rate) (a : Amplitude) : modes s a 0 = outerSeed s a := by
  funext i
  rw [modes,data_zero,Pack.flat_left]
  rfl

/-- The first allowed power occurs with a nonzero tensor for nonzero
outer amplitude. One regular latitude suffices to test this. -/
theorem coefficient_ne (s : Rate) (a : Amplitude) (ha : a ≠ 0) :
    ∃ x ∈ strip, x 4 = 0 ∧ ∃ i j, coefficient s a x i j ≠ 0 := by
  let x : Coord := ![0,0,1/2,0,0]
  refine ⟨x, by norm_num [strip,collar,x,Set.mem_Ioo],rfl,?_⟩
  by_contra! h
  have he (i j : Fin 4) := h i.castSucc j.castSucc
  simp only [coefficient,block,Fin.lastCases_castSucc,neg_eq_zero] at he
  have h00 := he 0 0
  have h01 := he 0 1
  have h02 := he 0 2
  have h03 := he 0 3
  have h11 := he 1 1
  have h12 := he 1 2
  have h13 := he 1 3
  have h22 := he 2 2
  have h23 := he 2 3
  have h33 := he 3 3
  norm_num [stress,x,frame,t,Geometry.coframe,Geometry.amplitudes,
    Geometry.cross,fibre,Matrix.mul_apply,Fin.sum_univ_succ,modes_zero] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  apply ha
  apply outerSeed_kernel s
  funext i
  fin_cases i <;> norm_num <;> linarith

structure Reflecting (s : Rate) (a : Amplitude) (H : MetricField) : Prop where
  agrees : ∀ (p : Domain) (x : Coord), x ∈ strip → 0 < x 4 →
    p.r = y (x 4) → p.m = x 2 → p.w = w s → ∀ ε : ℝ, ∀ i j,
      pull (background p + ε • H (x 0) p) (x 4) i j = extension s a ε x i j
  smooth : ∀ ε i j, ContDiffOn ℝ ∞ (fun x => extension s a ε x i j) strip
  even : ∀ ε x, extension s a ε (flip x) = extension s a ε x
  dirichlet : ∀ ε x, x 4 = 0 → extension s a ε x = block (Geometry.metric 1 (x 2)) 1
  normalizable : ∀ i j, ContDiffOn ℝ ∞ (fun x => coefficient s a x i j) strip
  nonzero : a ≠ 0 → ∃ x ∈ strip, x 4 = 0 ∧ ∃ i j, coefficient s a x i j ≠ 0

theorem reflecting (s : Rate) (a : Amplitude) : Reflecting s a (outerMode s a) := by
  refine ⟨?_,smooth_extension s a,extension_even s a,fixed_source s a,
    smooth_coefficient s a,coefficient_ne s a⟩
  intro p x hx hr hy hm _ ε i j
  have hp := base_eq p x hx hr.ne' hy hm i j
  have hh := outer_eq s a p x hx hr.ne' hy hm i j
  simp only [pull,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,extension] at *
  linear_combination hp + ε*hh

theorem cutoff_reflecting {s : Rate} {a b g : Amplitude}
    (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0) :
    Reflecting s b (cutoffField s a b g) := by
  refine { reflecting s b with agrees := ?_ }
  intro p x hx hr hy hm hw ε i j
  rw [cutoff_outer hmatch _ _ hw (hy.symm ▸ y_cutoff hx.1 hr.ne')]
  exact (reflecting s b).agrees p x hx hr hy hm hw ε i j

#print axioms coefficient_ne
#print axioms reflecting
#print axioms cutoff_reflecting
end PC3461.Evans.Reflect
