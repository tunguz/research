import EvansGaugeJets

/-! The first and second coordinate derivatives of the actual Lie
variation, including all terms supported in the transition. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Finset
open scoped ContDiff
noncomputable section
namespace PC3461.Evans.Symbol

def stepD (V : VectorProfile) (τ : ℝ) (p : Domain) (i j k : Idx) :=
  (gaugeResponse V τ p).weigh fun t => lineD i j t k

def stepDD (V : VectorProfile) (τ : ℝ) (p : Domain) (i j k l : Idx) :=
  (gaugeResponse V τ p).weigh fun t => lineDD i j t k l

theorem weigh_add (R : Response) (f g : Dir → Scalar) :
    R.weigh (fun t => f t + g t) = R.weigh f + R.weigh g := by
  simp only [Response.weigh,Scalar.val_add,add_mul,sum_add_distrib,mul_add]

theorem weigh_zero (R : Response) : R.weigh (fun _ => 0) = 0 := by simp [Response.weigh]

theorem block_zero (V : VectorProfile) (τ : ℝ) (p : Domain) (i j : Idx)
    (r : ℕ) (hr : r ≤ 2) :
    blockSum V τ p i j r (fun _ => 0) = 0 := by
  rw [blockSum_eq _ _ _ _ _ hr]
  simp

theorem stepD_eq (V : VectorProfile) (τ : ℝ) (p : Domain) (i j k : Idx) :
    stepD V τ p i j k = p.w * axis 0 k * blockSum V τ p i j 0 Function2.v +
      blockSum V τ p i j 0 (fun A => diff A k) +
      axis 4 k * blockSum V τ p i j 1 Function2.v := by
  fin_cases k <;> norm_num [stepD,lineD,axis,diff,weigh_add,Response.weigh_left,
    weigh_zero,block_zero _ _ _ _ _ 0 (by decide)] <;> rfl

variable {V : VectorProfile} (hV : ContDiffOn ℝ ∞ V (Ioi 0))
  (τ : ℝ) (p : Domain) (i j k : Idx)
include hV

theorem gauge_deriv :
    HasDerivAt (fun z => gaugeField (gaugeResponse V (advance τ k z) (slide p k z)) i j)
      (stepD V τ p i j k) 0 := by
  rw [stepD_eq]
  exact block_deriv hV τ p i j k (by decide : 0 ≤ 1) _ _ (fun A => chart_deriv A p k)

omit hV in
theorem stepDD_lat :
    stepDD V τ p i j k 2 =
      p.w * axis 0 k * blockSum V τ p i j 0 Function2.dm +
      blockSum V τ p i j 0 (fun A => second A k 2) +
      axis 4 k * blockSum V τ p i j 1 Function2.dm := by
  fin_cases k <;> norm_num [stepDD,lineDD,lineD,axis,second,weigh_add,Response.weigh_left,
    weigh_zero,block_zero _ _ _ _ _ 0 (by decide)] <;> rfl

omit hV in
theorem stepDD_rad :
    stepDD V τ p i j k 4 =
      (p.w * axis 0 k * blockSum V τ p i j 0 Function2.dr +
        blockSum V τ p i j 0 (fun A => second A k 4) +
        axis 4 k * blockSum V τ p i j 1 Function2.dr) +
      (p.w * axis 0 k * blockSum V τ p i j 1 Function2.v +
        blockSum V τ p i j 1 (fun A => diff A k) +
        axis 4 k * blockSum V τ p i j 2 Function2.v) := by
  fin_cases k <;> norm_num [stepDD,lineDD,lineD,axis,second,diff,weigh_add,
    Response.weigh_left,weigh_zero,block_zero _ _ _ _ _ 0 (by decide),
    block_zero _ _ _ _ _ 1 (by decide),Scalar.val_nat 2] <;>
    simp only [blockSum,gaugeResponse] <;> ring

theorem gauge_second (l : Idx) :
    HasDerivAt (fun z => stepD V (advance τ k z) (slide p k z) i j l)
      (stepDD V τ p i j k l) 0 := by
  fin_cases l
  · have he : stepDD V τ p i j k 0 = p.w * stepD V τ p i j k := by
      have hd (t : Dir) : lineDD i j t k 0 = Scalar.w * lineD i j t k := by
        fin_cases k <;> rfl
      simp only [stepDD,hd,Response.weigh_left,Scalar.val_w]
      rfl
    have hd (x : ℝ) (q : Domain) : stepD V x q i j 0 =
        q.w * gaugeField (gaugeResponse V x q) i j :=
      (gaugeResponse V x q).weigh_left Scalar.w (fun t => row i j t 0 Function2.v)
    rw [show (⟨0,by decide⟩ : Idx) = 0 from rfl,he]
    simp only [hd,slide_w]
    exact (gauge_deriv hV τ p i j k).const_mul p.w
  · have he (t : Dir) : lineDD i j t k 1 = 0 ∨ lineDD i j t k 1 = Scalar.w * 0 := by
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hz (t : Dir) : (lineDD i j t k 1).val p = 0 := by rcases he t with h|h <;> simp [h]
    change HasDerivAt (fun z => (gaugeResponse V (advance τ k z) (slide p k z)).weigh
      (fun _ => 0)) (stepDD V τ p i j k 1) 0
    simp only [Scalar.val_zero,stepDD,Response.weigh,gaugeResponse,hz,zero_mul,sum_const_zero,mul_zero]
    exact hasDerivAt_const _ _
  · rw [show (⟨2,by decide⟩ : Idx) = 2 from rfl,stepDD_lat]
    exact block_deriv hV τ p i j k (by decide : 0 ≤ 1) _ _ (fun A => chart_second A p k 2)
  · have he (t : Dir) : lineDD i j t k 3 = 0 ∨ lineDD i j t k 3 = Scalar.w * 0 := by
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hz (t : Dir) : (lineDD i j t k 3).val p = 0 := by rcases he t with h|h <;> simp [h]
    change HasDerivAt (fun z => (gaugeResponse V (advance τ k z) (slide p k z)).weigh
      (fun _ => 0)) (stepDD V τ p i j k 3) 0
    simp only [Scalar.val_zero,stepDD,Response.weigh,gaugeResponse,hz,zero_mul,sum_const_zero,mul_zero]
    exact hasDerivAt_const _ _
  · rw [show (⟨4,by decide⟩ : Idx) = 4 from rfl,stepDD_rad]
    have hr := block_deriv hV τ p i j k (by decide : 0 ≤ 1) Function2.dr
      (fun A => second A k 4) (fun A => chart_second A p k 4)
    have hv := block_deriv hV τ p i j k (by decide : 1 ≤ 1) Function2.v
      (fun A => diff A k) (fun A => chart_deriv A p k)
    have he (x : ℝ) (q : Domain) : stepD V x q i j 4 =
        blockSum V x q i j 0 Function2.dr + blockSum V x q i j 1 Function2.v :=
      weigh_add _ _ _
    simp only [he]
    exact hr.add hv

#print axioms gauge_deriv
#print axioms gauge_second
end PC3461.Evans.Symbol
