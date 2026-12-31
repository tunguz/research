import Turns.ReversalFirstVisits
import Turns.CycleTraceKernel

/-!
# Pole support from the Laurent projection of the marked trace

At a fixed degree in δ every term of V^m contains at least m powers
of τ and Δ in total. We project G^n times that polynomial by the
one-axis constant term. Marking a fast or a slow visit for the logarithmic
derivative costs at most one extra pole on its own axis. The resulting
signed bounds give the weight restrictions for the full three-axis
product, uniformly in all three δ-degrees.
-/

noncomputable section

namespace Turns.ReversalFirst

open Finset
open Leading (TraceIndex axisCT axisPoly_below axisCTDeriv_coeff)
open Leading.TraceWord (Phase slowV slowPart axisPart integrate)
open scoped Polynomial PowerSeries LaurentPolynomial

/-- The two variables are Δ on the outside and τ on the inside. -/
def VanishesTo (m : ℕ) (p : Phase) : Prop :=
  ∀ a b : ℕ, a + b < m → ((p.coeff b).coeff a) = 0

private theorem VanishesTo.mul {m n : ℕ} {p q : Phase}
    (hp : VanishesTo m p) (hq : VanishesTo n q) : VanishesTo (m + n) (p * q) := by
  intro a b h
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine sum_eq_zero ?_
  intro ij hij
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero ?_
  intro kl hkl
  have hi := mem_antidiagonal.mp hij
  have hk := mem_antidiagonal.mp hkl
  by_cases hx : kl.1 + ij.1 < m
  · rw [hp _ _ hx, zero_mul]
  · rw [hq _ _ (by omega), mul_zero]

private theorem VanishesTo.sum {m : ℕ} {ι : Type*} (s : Finset ι) (p : ι → Phase)
    (h : ∀ i ∈ s, VanishesTo m (p i)) : VanishesTo m (∑ i ∈ s, p i) := by
  intro a b hl
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  exact sum_eq_zero fun i hi => h i hi a b hl

/-- Evaluating the ray recurrence at τ = Δ = 0 gives the constant 2
at every degree. The subtraction in V removes it. -/
private theorem V_origin (d : ℕ) :
    ((PowerSeries.coeff d slowV).coeff 0).coeff 0 = 0 := by
  let e : Phase →+* ℤ := (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
  have hp (m : ℕ) :
      e (CyclicRays.pairPower (2 - Polynomial.C Polynomial.X - Polynomial.X)
        (1 - Polynomial.C Polynomial.X) m) = 2 := by
    induction m using Nat.twoStepInduction with
    | zero => rw [CyclicRays.pairPower, map_ofNat]
    | one => simp [CyclicRays.pairPower, e]
    | more m hm hm' =>
      rw [CyclicRays.pairPower, map_sub, map_mul, map_mul, hm, hm']
      norm_num [e]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  change e (PowerSeries.coeff d slowV) = 0
  rw [slowV, PowerSeries.coeff_mk, CyclicRays.coeffV, map_sub, hp, map_ofNat, sub_self]

theorem slow_degree (m d : ℕ) : VanishesTo m (PowerSeries.coeff d (slowV ^ m)) := by
  induction m generalizing d with
  | zero => exact fun a b h => by omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply VanishesTo.sum
    intro i _
    apply (ih i.1).mul
    intro a b h
    rw [show a = 0 by omega, show b = 0 by omega, V_origin]

theorem slowPart_degree (s : Bool) (m d : ℕ) :
    VanishesTo (m - s.toNat) (slowPart s m d) := by
  cases s
  · exact slow_degree m d
  · simp only [slowPart, ite_true, PowerSeries.coeff_mul, Bool.toNat_true]
    apply VanishesTo.sum
    intro i _
    have hv : VanishesTo 0 (PowerSeries.coeff i.1 Leading.TraceWord.markedV) :=
      fun _ _ h => by omega
    simpa only [zero_add] using hv.mul (slow_degree (m-1) i.2)

/-- A nonzero coefficient of a Laurent product arises from a pair of
nonzero coefficients. This implication allows arbitrary cancellations. -/
private theorem product_split {x y : ℤ[T;T⁻¹]} {i : ℤ} (h : (x * y).coeff i ≠ 0) :
    ∃ a b : ℤ, x.coeff a ≠ 0 ∧ y.coeff b ≠ 0 ∧ a + b = i := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at h
  obtain ⟨a, ha, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.sum] at h
  obtain ⟨b, hb, h⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨a,b,Finsupp.mem_support_iff.mp ha, Finsupp.mem_support_iff.mp hb, ?_⟩
  by_contra he
  exact h (ite_eq_right he)

/-- Signed lower bound on the Laurent exponent of τ. -/
def lower (n m : ℕ) : ℤ :=
  (if n > 0 then 1 else 0) - ((n - min n m : ℕ) : ℤ)

private theorem fast_bound {n m a b : ℕ} (hm : m ≤ a + b)
    {v : ℤ} (hv : (axisCT ℤ n b).coeff v ≠ 0) : lower n m ≤ a + v := by
  have h : -(a + v : ℤ) ≤ (if b < n then 2 * ((n : ℤ)-b)-1 else 0) - (n+a : ℤ) := by
    rw [axisCT] at hv
    split at hv
    · have hv' : (n : ℤ) ≤ v := le_of_not_gt (fun h' => hv (axisPoly_below _ _ _ _ h'))
      split <;> omega
    · have hv' : (n : ℤ) - (2 * ((n-b : ℕ) : ℤ)-1) ≤ v :=
        le_of_not_gt (fun h' => hv (axisPoly_below _ _ _ _ h'))
      split <;> omega
  have := one_axis hm h
  unfold lower
  omega

private theorem axisPart_bound {n m a b : ℕ} {f : Bool} (hm : m ≤ a + b)
    {v : ℤ} (hv : (axisPart f n b).coeff v ≠ 0) :
    lower n m - f.toNat ≤ a + v := by
  cases f
  · simpa using fast_bound hm (n := n) (v := v) hv
  · simp only [axisPart, ite_true, axisCTDeriv_coeff] at hv
    rw [Bool.toNat_true, Nat.cast_one]
    by_cases h : (axisCT ℤ n b).coeff (v + 1) = 0
    · rw [h, mul_zero, zero_add] at hv
      by_cases h' : (axisCT ℤ n b).coeff v = 0
      · rw [h', zero_add] at hv
        have := fast_bound hm hv
        unfold lower at *
        split_ifs at * <;> omega
      · have := fast_bound hm h'
        omega
    · have := fast_bound hm h
      omega

theorem integrate_bound {n m d : ℕ} {f s : Bool} {i : ℤ}
    (h : (integrate f n (slowPart s m d)).coeff i ≠ 0) :
    lower n m - f.toNat - s.toNat ≤ i := by
  rw [integrate, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,v,hu,hv,he⟩ := product_split hb
  rw [← Finsupp.mem_support_iff, LaurentPolynomial.support_coeff_toLaurent, mem_map] at hu
  obtain ⟨a,ha,hau⟩ := hu
  change (a : ℤ) = u at hau
  have hm : m - s.toNat ≤ a + b := by
    by_contra! hl
    apply Polynomial.mem_support_iff.mp ha
    exact slowPart_degree s m d a b hl
  have := axisPart_bound hm hv
  unfold lower at *
  omega

open Leading.TraceWord

/-- The trace-word index counts exactly the fast visits on each axis. -/
theorem fast_index (i : Index) (j : Fin 3) :
    fast (index i) j = a i.2.1.val j := by
  unfold fast index mkIndex active a
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_univ, true_and]
  generalize (i.2.1.val t) = u
  cases u <;> simp [axis]

theorem slow_index (i : Index) (j : Fin 3) :
    slow (index i) j = b i.2.1.val j := by
  unfold slow index mkIndex active b
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_compl, mem_univ, true_and]
  generalize (i.2.1.val t) = u
  cases u <;> simp [axis]

/-- Exactly one of the six compressed states is marked, even when
the same state is visited repeatedly. -/
private theorem marked_sum {n : ℕ} (w : Word n) :
    (∑ j, ((fastRoot w j).toNat : ℤ)) + (∑ j, ((slowRoot w j).toNat : ℤ)) = 1 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  unfold fastRoot slowRoot
  generalize (w 0) = u
  fin_cases u <;> decide

/-- The derivative may lower the least possible τ exponent by one. -/
theorem axisKernel_bound {i : Index} {j : Fin 3} {u : ℤ}
    (h : (axisKernel i.2.1.val j (i.2.2 j)).coeff u ≠ 0) :
    lower (fast (index i) j) (slow (index i) j) -
      (fastRoot i.2.1.val j).toNat - (slowRoot i.2.1.val j).toNat ≤ u := by
  rw [fast_index, slow_index]
  exact integrate_bound h

theorem supports_of_kernel {i : Index} {k : ℕ}
    (h : (kernel i).coeff (-(k : ℤ) - 1) ≠ 0) : Supports (index i) k := by
  rw [kernel, Fin.prod_univ_three] at h
  obtain ⟨uv,z,huv,hz,he⟩ := product_split h
  obtain ⟨u,v,hu,hv,he'⟩ := product_split huv
  have hall : (∑ j, (lower (fast (index i) j) (slow (index i) j) -
      (fastRoot i.2.1.val j).toNat - (slowRoot i.2.1.val j).toNat)) ≤ -(k : ℤ) - 1 := by
    rw [Fin.sum_univ_three, ← he, ← he']
    exact add_le_add (add_le_add (axisKernel_bound (i := i) hu)
      (axisKernel_bound (i := i) hv)) (axisKernel_bound (i := i) hz)
  simp only [lower, sum_sub_distrib] at hall
  have hcount : (∑ j, if fast (index i) j > 0 then (1 : ℤ) else 0) =
      ((used (index i)).card : ℤ) := by rw [← sum_filter]; simp [used]
  rw [hcount, ← Nat.cast_sum] at hall
  have := marked_sum i.2.1.val
  unfold Supports
  omega

end Turns.ReversalFirst
