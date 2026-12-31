import Turns.ReversalMomentExact
import Turns.ReversalMomentExactBounds
import Turns.ReversalMomentExactTable

/-! # Evaluation of the checked table at arbitrary parameter values -/

namespace Turns.ReversalMoment.Exact

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem term_valid (x U V : K) (t : Sparse.Term) (hs : safe t = true) :
    Valid x U V 17 |t.2| (t.2*radix^idx t)
      (aeval (point (x^2) x U V 0) (Sparse.evTerm t)) := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨h, hd⟩, hh⟩ := hs
  have h₁ : idx t % 18 = 2*t.1 .a + t.1 .x := by unfold idx; omega
  have h₂ : idx t / 18 % 9 = t.1 .y := by unfold idx; omega
  have h₃ : idx t / 162 = t.1 .z := by unfold idx; omega
  have hw : degree (idx t) ≤ 17 := by rw [degree, h₁, h₂, h₃]; exact h
  have he := Valid.mono x U V 17 (idx t) hw (by unfold idx; omega) t.2
  convert he using 1
  simp only [Sparse.evTerm, map_mul, map_pow, aeval_X, map_intCast, weight,
    h₁,h₂,h₃,hd,hh,pow_zero,mul_one,point,pow_add,pow_mul]
  ring

private theorem sparse_valid (x U V : K) (p : Sparse.Poly) (hp : p.all safe = true) :
    Valid x U V 17 (norm p) (pack p) (aeval (point (x^2) x U V 0) (Sparse.ev p)) := by
  induction p with
  | nil =>
    rw [Sparse.ev, map_zero]
    exact Valid.zero _ _ _ _ (by decide)
  | cons t r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [Sparse.ev, map_add]
    simpa only [norm, pack, List.map_cons, List.sum_cons] using
      (term_valid x U V t hp.1).add (ih hp.2)

theorem run_eq (x U V : K) (n : ℕ) (hn : n ∈ orders) :
    run x U V n = 2^n * row x U V n := by
  obtain ⟨hs,hb,he⟩ := table n hn
  have h := (sparse_valid x U V (L n) hs).scalar (2^n)
  rw [Int.cast_pow, Int.cast_ofNat, ← he] at h
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at hn
  exact (Good.run_ok x U V n (by omega) (by omega)).unique h le_rfl le_rfl hb

end Turns.ReversalMoment.Exact
