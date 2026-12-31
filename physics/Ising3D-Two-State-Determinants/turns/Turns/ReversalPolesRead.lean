import Turns.ReversalPolesBridge
import Turns.ReversalStraightMarkRows
import Mathlib.Algebra.BigOperators.Finprod

/-! # Signed observations in a common weighted Laurent expansion -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset ProjectionMoments Mark.Projection
variable {K : Type*} [CommRing K]

def cutIndex (b : Exp) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin 5 => b j.castSucc)

def peek (F : Graded (Phase K)) (j : ℕ) (i : ℤ) (e : Exponents) (b : Exp) : K :=
  (((PowerSeries.coeff j F).coeff i).coeff e).coeff (cutIndex b)

def passive (m : ℕ) (e : Exponents) : Prop :=
  (m < 1 → e.1 = 0) ∧ (m < 2 → e.2.1 = 0) ∧ (m < 3 → e.2.2 = 0)

instance (m : ℕ) (e : Exponents) : Decidable (passive m e) := by
  unfold passive
  infer_instance

def pick (n : ℕ) (b : Exp) (r : ℕ) (e : Exponents) : ℤ :=
  2*(n:ℤ) + 2*((b 0:ℤ)+b 1+b 2+b 3+b 4) + 2*r + e.1+e.2.1+e.2.2

def slice (m : ℕ) (b : Exp) (n : ℕ) (F : Graded (Phase K))
    (r : ℕ) (e : Exponents) : K :=
  if passive m e then ((factor m : K) * PowerSeries.coeff r (kernel K m e)) *
    peek F (b 5-2*r) (pick n b r e) e b else 0

def read (m : ℕ) (b : Exp) (n : ℕ) (F : Graded (Phase K)) : K :=
  ∑ r ∈ range (b 5+1), if 2*r ≤ b 5 then ∑ᶠ e : Exponents, slice m b n F r e else 0

theorem slice_sign {m n r : ℕ} {b : Exp} {F : Graded (Phase K)} {e : Exponents}
    (h : slice m b n F r e ≠ 0) :
    (if 1 ≤ m then e.1 < 0 else e.1 = 0) ∧
    (if 2 ≤ m then e.2.1 < 0 else e.2.1 = 0) ∧
    (if 3 ≤ m then e.2.2 < 0 else e.2.2 = 0) := by
  rw [slice] at h
  split at h
  · rename_i hp
    have hk : kernel K m e ≠ 0 := fun hk => h (by rw [hk,map_zero,mul_zero,zero_mul])
    rw [kernel] at hk
    refine ⟨?_,?_,?_⟩
    · split
      · rename_i hm
        by_contra ht
        exact hk (by rw [ite_eq_left hm,xi_eq e.1,ite_eq_right ht,zero_mul,zero_mul])
      · exact hp.1 (by omega)
    · split
      · rename_i hm
        by_contra ht
        exact hk (by rw [ite_eq_left hm,xi_eq e.2.1,ite_eq_right ht,mul_zero,zero_mul])
      · exact hp.2.1 (by omega)
    · split
      · rename_i hm
        by_contra ht
        exact hk (by rw [ite_eq_left hm,xi_eq e.2.2,ite_eq_right ht,mul_zero])
      · exact hp.2.2 (by omega)
  · contradiction

theorem slice_nonpos {m n r : ℕ} {b : Exp} {F : Graded (Phase K)} {e : Exponents}
    (h : slice m b n F r e ≠ 0) : e.1 ≤ 0 ∧ e.2.1 ≤ 0 ∧ e.2.2 ≤ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := slice_sign h
  exact ⟨by split at h₁ <;> omega, by split at h₂ <;> omega, by split at h₃ <;> omega⟩

theorem slice_finite (m : ℕ) (b : Exp) (n : ℕ) (F : Graded (Phase K)) (r : ℕ) :
    Function.HasFiniteSupport (slice m b n F r) := by
  let G := PowerSeries.coeff (b 5-2*r) F
  let d := G.order - pick n b r 0
  apply (Set.finite_Icc ((d,d,d) : Exponents) 0).subset
  intro e he
  change slice m b n F r e ≠ 0 at he
  obtain ⟨h₁,h₂,h₃⟩ := slice_nonpos he
  have hz : G.coeff (pick n b r e) ≠ 0 := by
    intro hz
    apply he
    unfold slice peek
    rw [show (PowerSeries.coeff (b 5-2*r) F).coeff (pick n b r e) = 0 from hz]
    simp
  have hl := HahnSeries.order_le_of_coeff_ne_zero hz
  change (d ≤ e.1 ∧ d ≤ e.2.1 ∧ d ≤ e.2.2) ∧ e.1 ≤ 0 ∧ e.2.1 ≤ 0 ∧ e.2.2 ≤ 0
  refine ⟨?_,h₁,h₂,h₃⟩
  simp only [d,pick,Prod.fst_zero,Prod.snd_zero] at hl ⊢
  omega

def ct (m : ℕ) (b : Exp) (n : ℕ) : Graded (Phase K) →+ K where
  toFun F := read m b n F
  map_zero' := by simp [read,slice,peek]
  map_add' F G := by
    rw [read,read,read,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · rw [← finsum_add_distrib (slice_finite _ _ _ _ _) (slice_finite _ _ _ _ _)]
      apply finsum_congr
      intro e
      by_cases he : passive m e <;> simp [slice,peek,mul_add,he]
    · simp

theorem ct_apply (m : ℕ) (b : Exp) (n : ℕ) (F : Graded (Phase K)) :
    ct m b n F = read m b n F := rfl

def reach (b : Exp) (n : ℕ) : ℤ :=
  2*(n:ℤ) + 2*((b 0:ℤ)+b 1+b 2+b 3+b 4) + 4*b 5

theorem ct_zero {a : ℤ} {F : Graded (Phase K)} {m : ℕ} {b : Exp} {n : ℕ}
    (h : At a F) (ha : reach b n < a) : ct m b n F = 0 := by
  rw [ct_apply,read]
  refine sum_eq_zero fun r _ => ?_
  split
  · rename_i hr
    apply finsum_eq_zero_of_forall_eq_zero
    intro e
    by_contra he
    obtain ⟨h₁,h₂,h₃⟩ := slice_nonpos he
    have hl : pick n b r e + 4 * ((b 5-2*r:ℕ):ℤ) < a := by
      unfold pick
      unfold reach at ha
      omega
    apply he
    simp [slice,peek,h _ _ hl]
  · rfl

theorem ct_close {a : ℤ} {F G : Graded (Phase K)} {m : ℕ} {b : Exp} {n : ℕ}
    (h : Close a F G) (ha : reach b n < a) : ct m b n F = ct m b n G := by
  rw [← sub_eq_zero,← map_sub]
  exact ct_zero h ha

end Turns.Reversal.Straight.Flux

