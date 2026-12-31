import Turns.ReversalDecayRing
import Turns.ReversalDecayClear

/-! # Derivatives preserving a coefficient ring

Taking the logarithm can introduce denominators. Every derivation preserving
the integral subring removes them after differentiation. We use the same
argument on several nested series and on the Laurent phase algebra.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries

variable {R : Type*} [CommRing R]

structure Diff (S : Subring R) where
  d : R →+ R
  rule : ∀ x y : R, d (x*y) = d x*y + x*d y
  mem : ∀ x ∈ S, d x ∈ S

namespace Diff
variable {S : Subring R} (D : Diff S)

def ps : Diff (psRing S) where
  d := {
    toFun := fun f => PowerSeries.mk fun i => D.d (coeff i f)
    map_zero' := by ext i; simp
    map_add' := by intros; ext i; simp
  }
  rule := by
    intro f g
    ext n
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,coeff_mk,coeff_mul,map_sum,D.rule,map_add,Finset.sum_add_distrib]
  mem := by
    intro f hf n
    change coeff n (PowerSeries.mk fun i => D.d (coeff i f)) ∈ S
    rw [coeff_mk]
    exact D.mem _ (mem_psRing.mp hf n)

theorem coeff_ps (f : R⟦X⟧) (n : ℕ) : coeff n (D.ps.d f) = D.d (coeff n f) :=
  coeff_mk n (fun i => D.d (coeff i f))

def eu (S : Subring R) : Diff (psRing S) where
  d := {
    toFun := fun f => X * derivative f
    map_zero' := by simp
    map_add' := by intros; simp [mul_add]
  }
  rule := by
    intro f g
    change X * d⁄dX (f*g) = (X * d⁄dX f)*g + f*(X * d⁄dX g)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  mem := by
    intro f hf n
    change coeff n (X * d⁄dX f) ∈ S
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul,coeff_derivative]
      exact S.mul_mem (mem_psRing.mp hf _) (S.add_mem (natCast_mem S _) S.one_mem)

theorem coeff_eu (S : Subring R) (f : R⟦X⟧) (n : ℕ) :
    coeff n ((eu S).d f) = (n:R) * coeff n f := by
  change coeff n (X * d⁄dX f) = _
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,mul_comm,Nat.cast_succ]

theorem pow (f : R) (i : ℕ) :
    D.d (f^(i+1)) = ((i:R)+1) * (D.d f * f^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ _ (i+1),D.rule,ih,pow_succ,Nat.cast_succ]
    ring

variable [Algebra ℚ R]

theorem log_mem {Z : R⟦X⟧} (h₀ : constantCoeff Z = 1) (h : Z ∈ psRing S) (n : ℕ) :
    D.d (coeff n (logOf Z)) ∈ S := by
  let f := 1-Z
  have hf := (psRing S).sub_mem (psRing S).one_mem h
  have hz : constantCoeff f = 0 := by simp [f,h₀]
  rw [show Z = 1-f by simp [f],Axis.coeff_log_complement f hz,Finset.sum_range_succ']
  simp only [Nat.cast_zero,div_zero,map_zero,zero_mul,add_zero,map_sum]
  apply S.sum_mem
  intro i _
  have hc : D.d (coeff n (f^(i+1))) = ((i:R)+1) *
      coeff n (D.ps.d f * f^i) := by
    rw [← D.coeff_ps,Diff.pow,add_mul,one_mul,map_add,PowerSeries.coeff_natCast_mul,
      add_mul,one_mul]
  rw [← Algebra.smul_def,map_rat_smul,hc,Algebra.smul_def,← mul_assoc]
  have he : algebraMap ℚ R (-1 / (↑(i+1 : ℕ):ℚ)) * ((i:R)+1) = -1 := by
    rw [← Nat.cast_succ,← map_natCast (algebraMap ℚ R),← map_mul,
      div_mul_cancel₀ _ (by positivity),map_neg,map_one]
  rw [he,neg_one_mul]
  exact S.neg_mem (mem_psRing.mp ((psRing S).mul_mem (D.ps.mem f hf)
    ((psRing S).pow_mem hf i)) n)

end Diff
end Turns.Reversal.ProjectionMoments.Pole
