import Turns.ReversalStraightFirstFaceSupport
import Turns.ReversalStraightPair

/-! # The first three parameter degrees of the projected logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Turns.Projection Taylor Finset

variable {K : Type*} [NormedField K] [CharZero K]

def part (K : Type*) [NormedField K] [CharZero K] (d : Exp) (m : ℕ) :=
  ∑ i ∈ box d, slot K d i m

omit [CharZero K] in
theorem pick_scale (d : Mon) (n : ℕ) (a b : (Vars K)⟦X⟧) :
    pick d (a * ((n : (Vars K)⟦X⟧)*b)) = (n:K⟦X⟧) * pick d (a*b) := by
  rw [mul_left_comm a,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem full_sum (d : Exp) :
    Taylor.logRow K (box d) d = part K d 0 + 6*part K d 1 + 12*part K d 2 + 8*part K d 3 := by
  simp only [Taylor.logRow,combined,total,part,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [slot,mul_add,map_add]
  rw [show (6:(Vars K)⟦X⟧) = ↑(6:ℕ) by norm_num,show (12:(Vars K)⟦X⟧) = ↑(12:ℕ) by norm_num,
    show (8:(Vars K)⟦X⟧) = ↑(8:ℕ) by norm_num,pick_scale,pick_scale,pick_scale]
  norm_num

theorem part_zero (d : Exp) (m : ℕ) (hm : m ≤ 3) (hd : d 0 + d 1 + d 4 < m) :
    part K d m = 0 := by
  refine sum_eq_zero fun i hi => ?_
  by_contra hh
  obtain ⟨ha,hb,_⟩ := slot_support d i hi m hm hh
  omega

theorem part_regular (d : Exp) : Pole.Poly (part K d 0) :=
  Pole.Poly.sum _ _ (fun i _ => regular_slot _ i)

theorem no_active (d : Exp) (hd : d 0 + d 1 + d 4 = 0) :
    Pole.Poly (Taylor.logRow K (box d) d) := by
  rw [full_sum,part_zero d 1 (by decide) (by omega),part_zero d 2 (by decide) (by omega),
    part_zero d 3 (by decide) (by omega)]
  simpa using part_regular (K := K) d

theorem part_unique (d : Exp) (m : ℕ) (hm : m ≤ 3) (hd : d 0 + d 1 + d 4 = m) :
    part K d m = slot K d (m,d 5,d 2) m := by
  rw [part,sum_eq_single_of_mem (m,d 5,d 2) (by rw [mem_box,mass_eq]; dsimp only; omega)]
  intro i hi hne
  by_contra hh
  obtain ⟨ha,hb,hc,he,_⟩ := slot_support d i hi m hm hh
  rw [mem_box,mass_eq] at hi
  exact hne (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

theorem just_one (d : Exp) (hd : d 0 + d 1 + d 4 = 1) (hℓ : d 2 = 0) :
    Taylor.logRow K (box d) d = part K d 0 + 6*slot K d (1,d 5,0) 1 := by
  rw [full_sum,part_zero d 2 (by decide) (by omega),part_zero d 3 (by decide) (by omega),
    part_unique d 1 (by decide) hd,hℓ,mul_zero,add_zero,mul_zero,add_zero]


theorem no_active_principal (d : Exp) (hd : d 0 + d 1 + d 4 = 0) (k : ℕ) (hk : 0 < k) :
    Taylor.principal K box d k = 0 := by
  apply Decay.principal_eq_zero_of_finiteTail _ (show -(k:ℤ) < 0 by omega)
  rw [Taylor.log_expand]
  obtain ⟨n,hn⟩ := no_active (K := K) d hd
  exact ⟨n+1,fun m hm => hn _ hm⟩

theorem principal_log (d : Exp) :
    Proper 0 (Taylor.logRow K (box d) d) (Taylor.principal K box d) := by
  refine ⟨Taylor.logLaurent K (box d) d, ?_, fun _ _ => rfl⟩
  rw [Taylor.log_expand,pow_zero,mul_one,sub_self]; exact Pole.Poly.zero

omit [CharZero K] in
theorem num_poly (n : ℕ) : Pole.Poly (n : K⟦X⟧) := by
  rw [← map_natCast (C : K →+* K⟦X⟧) n]; exact Pole.Poly.const _

theorem single_principal (d : Exp) (hd : d 0 + d 1 + d 4 = 1) (hℓ : d 2 = 0) :
    Proper 0 (6*slot K d (1,d 5,0) 1) (Taylor.principal K box d) := by
  refine ⟨Taylor.logLaurent K (box d) d, ?_, fun _ _ => rfl⟩
  rw [Taylor.log_expand,pow_zero,mul_one,just_one d hd hℓ,add_sub_cancel_right]
  exact part_regular d

theorem pair_principal
    (hq : ∀ a b : ℕ, 0 < a → a+b=2 → Pole.Poly (slot K q2Index (a,0,b) 1 * (1-X))) :
    Taylor.principal K box q2Index 2 = -2 := by
  have hd : q2Index 0 + q2Index 1 + q2Index 4 = 2 := rfl
  have hz : q2Index 5 = 0 := rfl
  have ht : q2Index 2 = 0 := rfl
  have hs : Pole.Poly (part K q2Index 1 * (1-X)) := by
    rw [part,Finset.sum_mul]
    refine Pole.Poly.sum _ _ fun i hi => ?_
    by_cases h : slot K q2Index i 1 = 0
    · rw [h,zero_mul]; exact Pole.Poly.zero
    obtain ⟨h₁,_,_,_,h₀⟩ := slot_support q2Index i hi 1 (by decide) h
    rw [mem_box,mass_eq] at hi
    obtain ⟨a,r,b⟩ := i
    specialize h₀ hz
    change r = 0 at h₀
    subst r
    dsimp only at hi h₁
    exact hq a b h₁ (by omega)
  have hh : Proper 0 ((Taylor.logRow K (box q2Index) q2Index) * (1-X))
      (fun k => Taylor.principal K box q2Index (k+1)) := by
    refine ⟨Taylor.logLaurent K (box q2Index) q2Index * LaurentPolynomial.T 1, ?_, ?_⟩
    · rw [pow_zero,mul_one,map_mul,Taylor.log_expand]
      have e := expand_T (R := K) 1
      rw [Nat.cast_one,pow_one] at e
      rw [e,sub_self]; exact Pole.Poly.zero
    · intro k _
      change Taylor.principal K box q2Index (k+1) = _
      rw [Taylor.principal,LaurentPolynomial.T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,
        Nat.cast_add,Nat.cast_one,neg_add]
  obtain ⟨f,hf,he⟩ := hh
  rw [full_sum,part_zero q2Index 3 (by decide) (by omega),
    part_unique q2Index 2 (by decide) hd,hz,ht,mul_zero,add_zero,add_mul,add_mul,
    mul_assoc 6,mul_assoc 12] at hf
  have h6 : Pole.Poly (6 : K⟦X⟧) := by simpa using (num_poly (K := K) 6)
  have hh' : Proper 0 (12*(slot K q2Index (2,0,0) 2*(1-X)))
      (fun k => Taylor.principal K box q2Index (k+1)) := by
    refine ⟨f,?_,he⟩
    convert hf.add (((part_regular (K := K) q2Index).mul
      (Pole.Poly.one.sub Pole.Poly.X)).add (h6.mul hs)) using 1
    ring
  have eq : slot K q2Index (2,0,0) 2 * (1-X)^2 = -X^2*C ((6:K)⁻¹) := pair_two K
  have h12 : (12:K⟦X⟧) * C ((6:K)⁻¹) = 2 := by
    rw [← map_ofNat (C : K →+* K⟦X⟧) 12,← map_mul,show (12:K)*(6:K)⁻¹=2 by norm_num,map_ofNat]
  have ha := hh'.leading (k:=1) (by decide) (-Polynomial.C 2 * Polynomial.X^2)
    (by
      rw [pow_one,mul_assoc 12,mul_assoc (slot _ _ _ _),← pow_two,eq,Polynomial.coe_mul,Polynomial.coe_neg,
        Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,map_ofNat]
      linear_combination -X^2*h12)
  simpa using ha

end Turns.Reversal.Straight.First.Face

