import Turns.ReversalStraightMarkData
import Turns.ReversalStraightMarkBare

/-! # The determinant with a single marked axis after specialization -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Data
open Finset Tensor
variable {K : Type*} [CommRing K] (d : Data K) (n : ℕ)
  (m : Finset (Fin 3)) (i j : Fin 3)

theorem rho_removed : Removed d.state.ρ := Removed.rho
theorem E_removed : Removed d.state.E := Removed.rho.left _
theorem e_removed : Removed d.state.e := Removed.e.left _
theorem p_removed : Removed d.state.p := (Removed.rho.left _).left _
theorem T_removed : Removed d.state.T := Removed.rho.left _
theorem a_removed : Removed d.state.a := by
  change Removed ((param 5)^2*C d.t)
  rw [sq]
  exact (Removed.rho.left _).left _

theorem ell_bare : BareBound m 1 d.state.ℓ :=
  ((d.rho_removed.left _).bound).sub (BareBound.q.right BareBound.two)

theorem pair_removed : Removed (d.pairTerm n i j) := by
  rw [pairTerm,cross]
  apply Removed.left
  apply Removed.left
  apply Removed.right
  split_ifs
  · exact (((d.E_removed.left _).left _).left _).neg
  · exact (d.e_removed.left _).left _
  · exact (d.e_removed.left _).left _
  · exact (d.E_removed.left _).neg

theorem w_bare : BareBound m 0 (d.site n i).w := by
  change BareBound m 0 (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i)
  split
  · exact (BareBound.C _).add d.a_removed.bound
  · exact (d.T_removed.left _).bound

theorem act_bare : BareBound m 0 (geo n (d.actStep i)) :=
  (((d.T_removed.bound.add d.rho_removed.bound).sub d.a_removed.bound).left
    (BareBound.C (d.u i))).geo n

theorem h_bare : BareBound m 0 (d.hTerm n i) := by
  rw [hTerm,normal]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,ite_eq_left ha,H,ite_eq_left (show (d.site n i).active = true from ha)]
    have he := d.p_removed.add (d.E_removed.right (2*d.state.ρ))
    have hw := (d.T_removed.neg.bound.add (d.w_bare n m i)).sub d.rho_removed.bound
    exact (((hw.sub (he.left _).bound).add (d.p_removed.right _).bound).left
      (BareBound.C (d.u i))).left (d.act_bare n m i)
  · rw [ite_eq_right ha,ite_eq_right ha]
    apply BareBound.mul _ (BareBound.L_inv i) (le_of_eq (add_neg_cancel (barePrice m i)).symm)
    exact ((BareBound.L_pos i).add (Removed.D.left _).bound).add
      ((d.rho_removed.left _).left _).bound

def uPrice (m : Finset (Fin 3)) (i : Fin 3) : ℤ := if i ∈ m then -1 else 1

theorem u_bare : BareBound m (uPrice m i) (d.uTerm n i) := by
  rw [uTerm,normal]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,ite_eq_left ha,U,ite_eq_left (show (d.site n i).active = true from ha)]
    have hz : BareBound m 0 (d.site n i).z := by
      change BareBound m 0 (if d.active i then C (d.z i) else _)
      rw [ite_eq_left ha]; exact BareBound.C _
    have hp := (((d.w_bare n m i).sub BareBound.two).pow 2).left hz
    have hq := (BareBound.q.sub (d.E_removed.right d.state.ρ).bound).left hp
    have hb := BareBound.B.left (d.w_bare n m i)
    have hu := (((hb.add (d.ell_bare m)).add hq).sub (BareBound.q.right BareBound.two)).neg
    exact ((hu.left (BareBound.C (d.u i))).left (d.act_bare n m i)).weaken
      (by unfold uPrice; split <;> decide)
  · rw [ite_eq_right ha,ite_eq_right ha]
    let c : ℤ := if i ∈ m then 1 else 0
    have hc : c ≤ barePrice m i := by unfold c barePrice; split <;> decide
    have h₁ : c ≤ 1 := by unfold c; split <;> decide
    have hl := (BareBound.L_pos (K:=K) (m:=m) i).weaken hc
    have hb := BareBound.B.plus ((BareBound.tau.weaken h₁).sub hl)
    have hv := (BareBound.V.left (BareBound.C (m:=m) d.x)).weaken (by omega : 1+c ≤ 2)
    apply ((hb.add hv).add ((d.rho_removed.left _).left _).bound).mul (BareBound.L_inv i)
    unfold uPrice barePrice c
    split <;> decide

theorem uu_bare (hm : m.card = 1) (hne : i ≠ j) :
    BareBound m 0 (d.uTerm n i * d.uTerm n j) := by
  apply (d.u_bare n m i).mul (d.u_bare n m j)
  by_cases hi : i ∈ m
  · simp [uPrice,hi,other hm hne hi]
  · simp only [uPrice,ite_eq_right hi]
    split <;> decide

theorem determinant_bare (hm : m.card = 1) : BareBound m 0 (d.determinant n) := by
  have h := d.h_bare n m
  have h₁₂ := d.uu_bare n m 1 2 hm (by decide)
  have h₂₀ := d.uu_bare n m 2 0 hm (by decide)
  have h₀₁ := d.uu_bare n m 0 1 hm (by decide)
  have h₃ : BareBound m 0 (2*d.uTerm n 0*d.uTerm n 1*d.uTerm n 2) := by
    rw [mul_assoc 2,mul_assoc]
    apply BareBound.right _ BareBound.two
    by_cases hi : (0 : Fin 3) ∈ m
    · apply h₀₁.mul (d.u_bare n m 2)
      simp [uPrice,other hm (by decide : (0 : Fin 3) ≠ 2) hi]
    · rw [mul_assoc]
      apply (d.u_bare n m 0).mul h₁₂
      simp [uPrice,hi]
  rw [determinant,tri,mul_assoc (d.hTerm n 0) (d.uTerm n 1),
    mul_assoc (d.hTerm n 1) (d.uTerm n 2),mul_assoc (d.hTerm n 2) (d.uTerm n 0)]
  exact ((((((h 0).left (h 1)).left (h 2)).sub ((h 0).left h₁₂)).sub ((h 1).left h₂₀)).sub
    ((h 2).left h₀₁)).sub h₃ |>.add ((d.pair_removed n 0 1).left _).bound
    |>.add ((d.pair_removed n 1 2).left _).bound |>.add ((d.pair_removed n 2 0).left _).bound

end Turns.Reversal.Straight.Mark.Data

