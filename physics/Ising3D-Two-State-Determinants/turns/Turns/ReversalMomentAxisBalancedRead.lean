import Turns.ReversalMomentAxisDualRead
import Turns.ReversalMomentAxisBalanced

/-!
# Matching a single active axis with the dual-number projection

In parameter weight k+2, the extra grading bound forces τ-degree at
most one for every surviving term. The first axis always has reflected
rank ⌊k/2⌋. The slope-zero terms use the derivative of *all* three
reflected numerator polynomials, including the two inactive axes.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries TrivSqZeroExt
open AddMonoidAlgebra (single)

variable {K : Type*} [Field K]

private theorem order_one (i : Ix) (h : oneActive i) :
    order i = i.2.1 + 2*i.2.2.1 + 1 := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  rw [order,axisOrder,axisOrder,axisOrder,ite_eq_left h₀,ite_eq_right (not_lt_of_ge h₁),
    ite_eq_right (not_lt_of_ge h₂)]
  omega

private theorem read_high (s : ℕ) (hs : 2 ≤ s) :
    (inr (1:Inactive K) : DualNumber (Inactive K)) ^ s = 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
  rw [hr,pow_add,sq,inr_mul_inr,zero_mul]

private theorem read_low (k : ℕ) (a : K) (A B : Inactive K) (m n : ℕ) :
    singleRead K k (inl (inactiveC K a) *
      (inr (1:Inactive K)^0 * (inl A ^ m * inl B ^ n))) =
      (reflected K (k/2)).coeff 1 * constantCoeff ((inactiveC K a * (A^m*B^n)).coeff 0) +
      (Nat.centralBinom (k/2):K) * coeff 1 ((inactiveC K a * (A^m*B^n)).coeff 0) := by
  rw [pow_zero,one_mul,inl_pow,inl_pow,inl_mul_inl,inl_mul_inl,
    singleRead_apply,snd_inl,fst_inl]
  simp

private theorem read_mid (k : ℕ) (a : K) (A B : Inactive K) (m n : ℕ) :
    singleRead K k (inl (inactiveC K a) *
      (inr (1:Inactive K)^1 * (inl A ^ m * inl B ^ n))) =
      (Nat.centralBinom (k/2):K) * constantCoeff ((inactiveC K a * (A^m*B^n)).coeff 0) := by
  rw [pow_one,inl_pow,inl_pow,inl_mul_inl,mul_comm (inr (1:Inactive K) : DualNumber _),
    ← mul_assoc,inl_mul_inl,inl_mul_inr,smul_eq_mul,mul_one,singleRead_apply,snd_inr,fst_inr]
  simp

variable [CharZero K]

theorem singleRead_eq_of_inactive (a : K) (k : ℕ) (hk : 2 ≤ k) (v : K⟦X⟧)
    (i : Ix) (hi : Safe i) (hd : 0 ≤ i.1 + 2*i.2.2.1)
    (hf : let m := i.2.2.2.1.toNat
          let n := i.2.2.2.2.toNat
          let F := (inactiveC K a * (inactiveD v (1,0)^m * inactiveD v (0,1)^n)).coeff 0
          let L := a * ((Nat.centralBinom m : K) * (Nat.centralBinom n : K))
          constantCoeff F = L ∧ 2*coeff 1 F = -((m+n : ℕ):K) * L) :
    representative oneActive k (k+2) (single i a) =
      -singleRead K k (if k+2 = i.1.toNat then
        (inl (inactiveC K a) : DualNumber (Inactive K)) *
          (inr (1:Inactive K) ^ (i.1+i.2.1+2*i.2.2.1).toNat *
            (inl (inactiveD v (1,0)) ^ i.2.2.2.1.toNat *
             inl (inactiveD v (0,1)) ^ i.2.2.2.2.toNat))
        else 0) := by
  rw [representative_single]
  by_cases hw : k+2 = i.1.toNat
  · rw [ite_eq_left hw]
    have hτ := hi.2.1
    by_cases hs : 2 ≤ (i.1+i.2.1+2*i.2.2.1).toNat
    · rw [read_high _ hs,zero_mul,mul_zero,map_zero,neg_zero]
      split
      · next h =>
        rw [project_single_zero _ _ (show -(k:ℤ) < order i by rw [order_one i h.2]; omega),
          neg_zero]
      · rfl
    have ha : oneActive i := by
      unfold oneActive
      simp only [Safe,cost] at hi
      omega
    rw [ite_eq_left ⟨hw.symm,ha⟩, neg_inj]
    have hc := order_one i ha
    obtain ⟨h₀,h₁,h₂⟩ := ha
    have hm : axisRank i.2.2.1 = k/2 := by rw [axisRank,ite_eq_left h₀]; omega
    have hn : axisRank i.2.2.2.1 = i.2.2.2.1.toNat := by
      rw [axisRank,ite_eq_right (not_lt_of_ge h₁)]
    have hl : axisRank i.2.2.2.2 = i.2.2.2.2.toNat := by
      rw [axisRank,ite_eq_right (not_lt_of_ge h₂)]
    dsimp only at hf
    rcases (show (i.1+i.2.1+2*i.2.2.1).toNat = 0 ∨
      (i.1+i.2.1+2*i.2.2.1).toNat = 1 by omega) with h|h
    · rw [h,read_low,show -(k:ℤ) = order i+1 by omega,hf.1]
      apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
      rw [project_single_next,rank,lead,hm,hn,hl]
      have h' := hf.2
      simp only [Nat.cast_add] at h' ⊢
      linear_combination
        -(a * (Nat.centralBinom i.2.2.2.1.toNat:K) * (Nat.centralBinom i.2.2.2.2.toNat:K)) *
          (reflected_linear K (k/2)) -
        (Nat.centralBinom (k/2):K) * h'
    · rw [h,read_mid,show -(k:ℤ) = order i by omega,hf.1,project_single_head,
        lead,hm,hn,hl]
      ring
  · rw [ite_eq_right hw,ite_eq_right (fun h => hw h.1.symm),map_zero,neg_zero]

theorem singleRead_eq (a : K) (k : ℕ) (hk : 2 ≤ k) (v : K⟦X⟧)
    (hv : constantCoeff v = 1) (hv' : 2*coeff 1 v = -1)
    (i : Ix) (hi : Safe i) (hd : 0 ≤ i.1 + 2*i.2.2.1) :
    representative oneActive k (k+2) (single i a) =
      -singleRead K k (if k+2 = i.1.toNat then
        (inl (inactiveC K a) : DualNumber (Inactive K)) *
          (inr (1:Inactive K) ^ (i.1+i.2.1+2*i.2.2.1).toNat *
            (inl (inactiveD v (1,0)) ^ i.2.2.2.1.toNat *
             inl (inactiveD v (0,1)) ^ i.2.2.2.2.toNat))
        else 0) :=
  singleRead_eq_of_inactive a k hk v i hi hd (inactive_ct a v hv hv' _ _)

end Turns.ReversalMoment.Cone
