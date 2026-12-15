import EvansCoupledPath
import EvansLieBasesProof

/-! Realize the four blocks by derivatives of one actual radial displacement.
There is no residual gauge equation imposed on this displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Set Finset
open scoped ContDiff
noncomputable section
namespace PC3461.Evans.Symbol

abbrev VectorProfile := ℝ → Amplitude

def profileD (V : VectorProfile) (n : ℕ) (l : Idx) : ℝ → ℝ :=
  Nat.rec (fun y => V y l) (fun _ f => deriv f) n

def gaugeResponse (V : VectorProfile) (τ : ℝ) (p : Domain) : Response :=
  ⟨p,Real.exp (p.w*τ),fourBlocks (fun l => profileD V 0 l p.r) (fun l => profileD V 1 l p.r)
    (fun l => profileD V 2 l p.r) (fun l => profileD V 3 l p.r)⟩

theorem profileD_smooth {V : VectorProfile} (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (n : ℕ) (l : Idx) :
    ContDiffOn ℝ ∞ (profileD V n l) (Ioi 0) := by
  induction n with
  | zero => exact contDiffOn_pi.mp hV l
  | succ n ih => exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

theorem profileD_deriv {V : VectorProfile} (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (y : ℝ)
    (hy : 0 < y) (n : ℕ) (l : Idx) :
    HasDerivAt (profileD V n l) (profileD V (n+1) l y) y :=
  (((profileD_smooth hV n l).differentiableOn (by simp)).differentiableAt
    (Ioi_mem_nhds hy)).hasDerivAt

def blockSum (V : VectorProfile) (τ : ℝ) (p : Domain) (i j : Idx)
    (r : ℕ) (f : Function2 → Scalar) :=
  (gaugeResponse V τ p).weigh fun t => row i j t r f

theorem blockSum_eq (V : VectorProfile) (τ : ℝ) (p : Domain) (i j : Idx) {r : ℕ}
    (hr : r ≤ 2) (f : Function2 → Scalar) :
    blockSum V τ p i j r f = Real.exp (p.w*τ) * ∑ l,
      (((f (B0 i j l)).val p + p.w * (f (B1 i j l)).val p) * profileD V r l p.r +
        (f (B2 i j l)).val p * profileD V (r+1) l p.r) := by
  simp only [blockSum,gaugeResponse,Response.weigh]
  rw [Fin.sum_univ_add (a := 10) (b := 10),Fin.sum_univ_add (a := 5) (b := 5),
    Fin.sum_univ_add (a := 5) (b := 5)]
  interval_cases r <;>
    simp only [row,putPair,fourBlocks,Fin.append_left,Fin.append_right,Scalar.val_zero,
      Scalar.val_add,Scalar.val_mul,Scalar.val_w,zero_mul,sum_const_zero,
      sum_add_distrib,add_zero,zero_add]

theorem gaugeField_eq {V : VectorProfile} (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (τ : ℝ) (p : Domain) (i j : Idx) :
    gaugeField (gaugeResponse V τ p) i j = lie V τ p i j := by
  change blockSum V τ p i j 0 Function2.v = _
  rw [blockSum_eq _ _ _ _ _ (by decide : 0 ≤ 2),
    lie_eq_base V τ p (v := fun l => profileD V 1 l p.r) (profileD_deriv hV p.r p.hr 0)]
  rfl

theorem block_deriv {V : VectorProfile} (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (τ : ℝ) (p : Domain) (i j k : Idx) {r : ℕ} (hr : r ≤ 1)
    (f df : Function2 → Scalar)
    (h : ∀ A, HasDerivAt (fun z => (f A).val (slide p k z)) ((df A).val p) 0) :
    HasDerivAt (fun z => blockSum V (advance τ k z) (slide p k z) i j r f)
      (p.w * axis 0 k * blockSum V τ p i j r f +
      blockSum V τ p i j r df + axis 4 k * blockSum V τ p i j (r+1) f) 0 := by
  have hd (n : ℕ) (l : Idx) :
      HasDerivAt (fun z => profileD V n l (slide p k z).r)
        (axis 4 k * profileD V (n+1) l p.r) 0 := by
    have hj : HasDerivAt (profileD V n l) (profileD V (n+1) l p.r) (slide p k 0).r := by
      rw [slide_zero]; exact profileD_deriv hV p.r p.hr n l
    exact hj.scomp 0 (slide_r p k)
  simp only [blockSum_eq _ _ _ _ _ (show r ≤ 2 by omega),
    blockSum_eq _ _ _ _ _ (show r+1 ≤ 2 by omega),slide_w]
  have ht := ((advance_deriv τ k).const_mul p.w).exp
  apply (ht.mul (HasDerivAt.fun_sum (u := univ) fun l _ =>
    (((h (B0 i j l)).add ((h (B1 i j l)).const_mul p.w)).mul (hd r l)).add
      ((h (B2 i j l)).mul (hd (r+1) l)))).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,slide_zero,advance_zero,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

#print axioms blockSum_eq
#print axioms gaugeField_eq
#print axioms block_deriv
end PC3461.Evans.Symbol
