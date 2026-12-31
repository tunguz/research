import Turns.ReversalPolesDiagonal
/-!
# Simultaneous substitution of the outer variable by a multiple of the inner one

Its coefficient of order m depends on exactly one finite diagonal,
even when both input series have infinite support.
-/
noncomputable section
namespace Turns.ReversalMixed.Universal
open PowerSeries

namespace Fusion

variable {S : Type*} [CommRing S] (a : S)

def fuse (F : S⟦X⟧⟦X⟧) : S⟦X⟧ :=
  mk fun m => ∑ y ∈ Finset.range (m+1), coeff (m-y) (coeff y F) * a ^ y

theorem const (f : S⟦X⟧) : fuse a (C f) = f := by
  ext1 m
  rw [fuse,coeff_mk,Finset.sum_eq_single 0]
  · simp
  · intro y _ hy
    rw [coeff_C,ite_eq_right hy,map_zero,zero_mul]
  · simp

theorem add (F G : S⟦X⟧⟦X⟧) : fuse a (F+G) = fuse a F + fuse a G := by
  ext1 m
  simp only [fuse,map_add,coeff_mk,add_mul,Finset.sum_add_distrib]

theorem shift (F : S⟦X⟧⟦X⟧) : fuse a (X * F) = X * (C a * fuse a F) := by
  ext1 m
  cases m with
  | zero => simp [fuse]
  | succ m =>
    rw [coeff_succ_X_mul,coeff_C_mul,fuse,coeff_mk,fuse,coeff_mk,Finset.sum_range_succ',
      coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,map_zero,
      zero_mul,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [coeff_succ_X_mul,Nat.succ_sub_succ,pow_succ]
    ring

theorem head_coeff (F : S⟦X⟧⟦X⟧) :
    constantCoeff (fuse a F) = constantCoeff (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply,fuse,coeff_mk]
  simp

theorem mul (F G : S⟦X⟧⟦X⟧) : fuse a (F * G) = fuse a F * fuse a G := by
  ext1 m
  induction m generalizing F G with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,head_coeff,map_mul]
  | succ m ih =>
    obtain ⟨F',f,rfl⟩ : ∃ (T : S⟦X⟧⟦X⟧) (t : S⟦X⟧), F = X*T+C t :=
      ⟨_,_,eq_X_mul_shift_add_const F⟩
    obtain ⟨G',g,rfl⟩ : ∃ (T : S⟦X⟧⟦X⟧) (t : S⟦X⟧), G = X*T+C t :=
      ⟨_,_,eq_X_mul_shift_add_const G⟩
    rw [add_mul,mul_add (C f),mul_assoc X,mul_left_comm (C f) X,← map_mul C,
      add,shift,add,shift,const,add,shift,const,add,shift,const]
    have hh : (X * (C a * fuse a F') + f) * (X * (C a * fuse a G') + g) =
        X * (C a * (fuse a F' * (X * (C a * fuse a G') + g))) +
          (X * (C a * (f * fuse a G')) + f*g) := by ring
    rw [hh]
    simp only [map_add,coeff_succ_X_mul,coeff_C_mul,ih,add,shift,const]

def map : S⟦X⟧⟦X⟧ →+* S⟦X⟧ where
  toFun := fuse a
  map_zero' := by simpa using const a 0
  map_one' := by simpa using const a 1
  map_add' := add a
  map_mul' := mul a

theorem map_C (f : S⟦X⟧) : map a (C f) = f := const a f

theorem map_X : map a X = C a * X := by
  change fuse a X = _
  have h : fuse a 1 = 1 := map_one (map a)
  simpa [h,mul_comm] using shift a 1

end Fusion
end Turns.ReversalMixed.Universal
