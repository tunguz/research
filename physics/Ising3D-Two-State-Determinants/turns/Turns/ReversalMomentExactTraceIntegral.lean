import Turns.ReversalMomentExactTraceLift

/-!
# Prime-to-three principal parts commute with the specialization

The Euler derivative has an integral lift at every marker degree. Reducing
its lift first at x,j,q and then at 0,0,0 yields the same coefficient if
the three parameters are small. Transfer the strict bound to the Laurent
polynomial via the local derivative and cancel the unit k only at the end.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open Reversal.Poles (integers residue unit_iff_norm_one valnorm_lt)
open PowerSeries IsUltrametricDist
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem principal_lt {f : K[T;T⁻¹]} {k : ℕ} (hu : IsUnit (k : integers K))
    (hf : ∀ n, 0 < n → ‖traceCoeff f n‖ < 1) : ‖f.coeff (-(k:ℤ))‖ < 1 := by
  have h (n : ℕ) : ‖traceCoeff f n‖ < 1 := by
    cases n with
    | zero => simp [traceCoeff]
    | succ n => exact hf _ (Nat.succ_pos n)
  obtain ⟨g,hg,hc⟩ := Decay.exists_euler f
  have hd (n : ℕ) : coeff n (Decay.expand g) = traceCoeff f n - traceCoeff f (n+1) := by
    rw [hg, sub_mul,one_mul,map_sub,coeff_derivative]
    simp only [traceCoeff, Nat.cast_add, Nat.cast_one, sub_left_inj]
    cases n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
  have he (n : ℕ) : ‖coeff n (Decay.expand g)‖ < 1 := by
    rw [hd, sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans_lt
    exact max_lt (h n) (by rw [norm_neg]; exact h _)
  have hk' : ‖(k:K)‖ = 1 := by
    have hh := (unit_iff_norm_one _).mp hu
    rwa [← ValuationSubring.subtype_apply, map_natCast] at hh
  have h' := Precision.norm_coeff_lt zero_lt_one he (-(k:ℤ))
  rwa [hc, norm_mul, Int.cast_neg, norm_neg, Int.cast_natCast, hk', one_mul] at h'

variable [CharZero K]

theorem raw_integral (h3 : ‖(3:K)‖ < 1) (x j q p e g b : integers K)
    (m k : ℕ) (hk : ¬ 3 ∣ k) :
    ‖(raw (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K) m).coeff (-(k:ℤ))‖ ≤ 1 := by
  obtain ⟨h,hh⟩ := half_unit h3
  let f := raw (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K) m
  have he (n : ℕ) :
      coeff n (X * derivative (Decay.expand f)) ∈ (integers K).subtype.range := by
    cases n with
    | zero => simp
    | succ n =>
      refine ⟨lift h x j q p e g b m (n+1), ?_⟩
      rw [coeff_succ_X_mul, coeff_derivative]
      have h' := raw_row h x j q p e g b hh m (n+1) (Nat.succ_pos _)
      rw [traceCoeff, Nat.cast_succ] at h'
      exact h'.symm
  obtain ⟨a,ha⟩ := Decay.principal_mem_of_unit he (nat_unit h3 hk)
  change ‖f.coeff (-(k:ℤ))‖ ≤ 1
  rw [← ha]
  exact a.property

theorem raw_diff (h3 : ‖(3:K)‖ < 1) (x j q p e g b : integers K)
    (m k : ℕ) (hk : ¬ 3 ∣ k)
    (hx : ‖(x:K)‖ < 1) (hj : ‖(j:K)‖ < 1) (hq : ‖(q:K)‖ < 1) :
    ‖(raw (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K) m).coeff (-(k:ℤ)) -
      (raw 0 0 0 (p:K) (e:K) (g:K) (b:K) m).coeff (-(k:ℤ))‖ < 1 := by
  obtain ⟨h,hh⟩ := half_unit h3
  let f := raw (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K) m
  let a := raw 0 0 0 (p:K) (e:K) (g:K) (b:K) m
  have hu : ∀ n, 0 < n → ‖traceCoeff (f-a) n‖ < 1 := by
    intro n hn
    have he : traceCoeff (f-a) n = traceCoeff f n - traceCoeff a n := by
      simp only [traceCoeff, map_sub, sub_mul]
    have ha : traceCoeff a n = (lift h 0 0 0 p e g b m n : K) :=
      raw_row h 0 0 0 p e g b hh m n hn
    rw [he, ha]
    dsimp only [f]
    rw [raw_row h x j q p e g b hh m n hn]
    change ‖(integers K).subtype _ - (integers K).subtype _‖ < 1
    rw [← map_sub, ValuationSubring.subtype_apply, ← valnorm_lt, map_sub,
      lift_specialize h x j q p e g b ((valnorm_lt _).mpr hx) ((valnorm_lt _).mpr hj)
        ((valnorm_lt _).mpr hq), sub_self]
  have hr := principal_lt (nat_unit h3 hk) hu
  rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hr

end Turns.ReversalMoment.Cone
