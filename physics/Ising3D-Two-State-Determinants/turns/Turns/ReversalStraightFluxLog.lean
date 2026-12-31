import Turns.ReversalStraightFluxLogDef

/-!
# Multiplication of finite logarithm windows

Insert a polynomial marker in both complements and retain all terms through
the cutoff. At higher degrees we use only membership in an additive subgroup
for each rationally weighted mixed power. The subgroup need not be an ideal.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset
open scoped Polynomial PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace Short
open PowerSeries

theorem coeff_log {N n : ℕ} {F : R⟦X⟧} (hn : n ≤ N) (hf : constantCoeff F = 1) :
    coeff n (shortLog N F) = coeff n (logOf F) := by
  have hz : constantCoeff (1-F) = 0 := by simp [hf]
  have he := Axis.coeff_log_complement (1-F) hz n
  rw [sub_sub_cancel,sum_range_succ'] at he
  rw [he,shortLog,map_sum]
  simp only [PowerSeries.algebraMap_apply,coeff_C_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    div_zero,map_zero,zero_mul,add_zero]
  symm
  refine sum_subset (range_mono hn) ?_
  intro j _ hj
  rw [mem_range,not_lt] at hj
  obtain ⟨H,hH⟩ := X_dvd_iff.mpr hz
  rw [hH,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega),mul_zero]

theorem coeff_poly_log {N n : ℕ} {F : R[X]} (hn : n ≤ N)
    (hf : constantCoeff (F : R⟦X⟧) = 1) :
    (shortLog N F).coeff n = coeff n (logOf (F : R⟦X⟧)) := by
  rw [← coeff_log hn hf,← Polynomial.coeff_coe]
  change coeff n (Polynomial.coeToPowerSeries.ringHom (shortLog N F)) = _
  rw [shortLog_map]
  rfl

theorem low {N n : ℕ} {F G : R[X]} (hn : n ≤ N)
    (hf : constantCoeff (F : R⟦X⟧) = 1) (hg : constantCoeff (G : R⟦X⟧) = 1) :
    (shortLog N (F*G) - (shortLog N F + shortLog N G)).coeff n = 0 := by
  rw [Polynomial.coeff_sub,Polynomial.coeff_add,coeff_poly_log hn hf,coeff_poly_log hn hg,
    coeff_poly_log hn (F := F*G) (by rw [Polynomial.coe_mul,map_mul,hf,hg,mul_one]),
    Polynomial.coe_mul,Axis.logOf_mul _ _ hf hg,map_add,sub_self]

end Short

namespace Short
open Polynomial
variable (x y : R)

def span : AddSubgroup R[X] := AddSubgroup.closure
  {P | ∃ (q : ℚ) (a b : ℕ), P = monomial (a+b) (algebraMap ℚ R q * x^a * y^b)}

theorem gen (q : ℚ) (a b : ℕ) :
    monomial (a+b) (algebraMap ℚ R q * x^a * y^b) ∈ span x y :=
  AddSubgroup.subset_closure ⟨q,a,b,rfl⟩

theorem scalar (q : ℚ) : algebraMap ℚ R[X] q ∈ span x y := by
  simpa only [pow_zero,mul_one,add_zero,Polynomial.algebraMap_apply,monomial_zero_left] using
    gen x y q 0 0

theorem mul {F G : R[X]} (hf : F ∈ span x y) (hg : G ∈ span x y) : F*G ∈ span x y := by
  unfold span at *
  refine AddSubgroup.closure_induction₂ (p := fun f g _ _ => f*g ∈ span x y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨q,a,b,rfl⟩ ⟨s,c,d,rfl⟩
    rw [monomial_mul_monomial,add_add_add_comm]
    have h := gen x y (q*s) (a+c) (b+d)
    rw [map_mul (algebraMap ℚ R),pow_add,pow_add] at h
    convert h using 2
    ring
  · intros; rw [zero_mul]; exact (span x y).zero_mem
  · intros; rw [mul_zero]; exact (span x y).zero_mem
  · intro _ _ _ _ _ _ h k; rw [add_mul]; exact (span x y).add_mem h k
  · intro _ _ _ _ _ _ h k; rw [mul_add]; exact (span x y).add_mem h k
  · intro _ _ _ _ h; rw [neg_mul]; exact (span x y).neg_mem h
  · intro _ _ _ _ h; rw [mul_neg]; exact (span x y).neg_mem h

theorem constant : (1 : R[X]) ∈ span x y := by simpa only [map_one] using scalar x y 1

theorem pow {F : R[X]} (hf : F ∈ span x y) (k : ℕ) : F^k ∈ span x y := by
  induction k with
  | zero => rw [pow_zero]; exact constant x y
  | succ k ih => rw [pow_succ]; exact mul x y ih hf

theorem short {F : R[X]} (hf : F ∈ span x y) (N : ℕ) : shortLog N F ∈ span x y :=
  (span x y).sum_mem fun _ _ => mul x y (scalar x y _)
    (pow x y ((span x y).sub_mem (constant x y) hf) _)

theorem tail {F : R[X]} (hf : F ∈ span x y) (N : ℕ) (I : AddSubgroup R)
    (h : ∀ t : ℚ, ∀ a b : ℕ, N < a+b → algebraMap ℚ R t * x^a * y^b ∈ I) :
    F.eval 1 - (∑ m ∈ range (N+1), F.coeff m) ∈ I := by
  unfold span at hf
  induction hf using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨t,a,b,rfl⟩ := hP
    simp only [eval_monomial,one_pow,mul_one,coeff_monomial,Finsupp.single_apply,
      sum_ite_eq, mem_range]
    split
    · rw [sub_self]; exact I.zero_mem
    · rw [sub_zero]; exact h _ _ _ (by omega)
  | zero => simp
  | add P Q _ _ hp hq =>
    simp only [eval_add,coeff_add,sum_add_distrib,add_sub_add_comm]
    exact I.add_mem hp hq
  | neg P _ hp =>
    simp only [eval_neg,coeff_neg,sum_neg_distrib]
    rw [neg_sub_neg,← neg_sub]
    exact I.neg_mem hp

def mark (x : R) : R[X] := 1 - monomial 1 (1-x)

omit [Algebra ℚ R] in
theorem origin (z : R) : PowerSeries.constantCoeff (mark z : R⟦X⟧) = 1 := by
  rw [mark, Polynomial.coe_sub,Polynomial.coe_one,map_sub,map_one,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coe_monomial,PowerSeries.coeff_monomial,ite_eq_right (by decide),sub_zero]

omit [Algebra ℚ R] in
theorem target (z : R) : evalRingHom 1 (mark z) = z := by
  change eval 1 _ = _
  rw [mark,eval_sub,eval_one,eval_monomial,one_pow,mul_one,sub_sub_cancel]

end Short

open Short in
theorem shortLog_mul_mem (N : ℕ) (f g : R) (I : AddSubgroup R)
    (h : ∀ t : ℚ, ∀ a b : ℕ, N < a+b → algebraMap ℚ R t * (1-f)^a * (1-g)^b ∈ I) :
    shortLog N (f*g) - (shortLog N f + shortLog N g) ∈ I := by
  let S := span (1-f) (1-g)
  have hf : mark f ∈ S := by
    apply S.sub_mem (constant _ _)
    simpa only [map_one,one_mul,pow_one,pow_zero,mul_one,add_zero] using gen (1-f) (1-g) 1 1 0
  have hg : mark g ∈ S := by
    apply S.sub_mem (constant _ _)
    simpa only [map_one,one_mul,pow_one,pow_zero,mul_one,zero_add] using gen (1-f) (1-g) 1 0 1
  let H := shortLog N (mark f * mark g) - (shortLog N (mark f) + shortLog N (mark g))
  have hm : H ∈ S := S.sub_mem (short _ _ (Short.mul _ _ hf hg) _)
    (S.add_mem (short _ _ hf _) (short _ _ hg _))
  have hs := tail _ _ hm N I h
  have hz : ∑ m ∈ range (N+1), H.coeff m = 0 := by
    refine sum_eq_zero fun m h₁ => low ?_ (origin f) (origin g)
    exact Nat.le_of_lt_succ (mem_range.mp h₁)
  rw [hz,sub_zero] at hs
  change Polynomial.evalRingHom 1 H ∈ I at hs
  unfold H at hs
  rwa [map_sub,map_add,shortLog_map,shortLog_map,shortLog_map,map_mul,target,target] at hs

theorem shortLog_mul (N : ℕ) (f g : R)
    (h : ∀ a b : ℕ, N < a+b → (1-f)^a * (1-g)^b = 0) :
    shortLog N (f*g) = shortLog N f + shortLog N g := by
  apply sub_eq_zero.mp
  apply (AddSubgroup.mem_bot (G := R)).mp
  refine shortLog_mul_mem N f g ⊥ fun t a b hab => ?_
  rw [mul_assoc,h a b hab,mul_zero]
  exact (⊥ : AddSubgroup R).zero_mem

end Turns.Reversal.Straight.Infinity.Jet
