import Turns.ReversalStraightFluxCost

/-! # Filtration and truncation estimates for signed phase costs -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial
open scoped LaurentPolynomial
variable {K : Type*} [CommRing K] {m : ℕ} {a b : ℤ} {x y u v : Ring K}

theorem cost_zero (m : ℕ) : cost m 0 = 0 := by simp [cost]

theorem cost_add (m : ℕ) (p q : Index) :
    cost m (p+q) = cost m p + cost m q := by
  rw [cost,cost,cost,add_add_add_comm,← sum_add_distrib]
  congr 1
  · simp only [Finsupp.add_apply,Nat.cast_add]; omega
  · refine sum_congr rfl fun _ _ => ?_
    split <;> simp only [Finsupp.add_apply,Nat.cast_add] ; omega

namespace High

theorem mono (h : High m a x) (e : b ≤ a) : High m b x :=
  fun u hu => h u (hu.trans_le e)

theorem zero : High m a (0 : Ring K) := by
  intro u _
  rfl

theorem c (k : K[T;T⁻¹]) : High m 0 (C k : Ring K) := by
  intro u hu
  rw [coeff_C]
  split
  · subst u
    rw [cost_zero] at hu
    exact (lt_irrefl _ hu).elim
  · rfl

theorem one : High m 0 (1 : Ring K) := by simpa using c (m:=m) (1:K[T;T⁻¹])

theorem add (h : High m a x) (j : High m a y) : High m a (x+y) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h _ hu,j _ hu,add_zero]

theorem sub (h : High m a x) (j : High m a y) : High m a (x-y) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,h _ hu,j _ hu,sub_zero]

theorem neg (h : High m a x) : High m a (-x) := by simpa using zero.sub h

theorem mul (h : High m a x) (j : High m b y) : High m (a+b) (x*y) := by
  intro u hu
  rw [coeff_mul]
  refine sum_eq_zero fun i hi => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi,cost_add] at hu
  by_cases g : cost m i.1 < a
  · rw [h _ g,zero_mul]
  · rw [j _ (by omega),mul_zero]

theorem pow (h : High m a x) (k : ℕ) : High m (a*k) (x^k) := by
  induction k with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact one
  | succ k ih => rw [Nat.cast_succ,mul_add,mul_one,pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ring K)
    (h : ∀ i ∈ s, High m a (f i)) : High m a (∑ i ∈ s, f i) := by
  intro u hu
  rw [coeff_sum]
  exact sum_eq_zero fun i hi => h i hi _ hu

theorem geom (h : High m 1 x) (N : ℕ) : High m 0 (Jet.geom x N) :=
  sum _ _ fun i _ => (h.pow i).mono (by omega)

theorem geom_sub (h : High m 1 x) {N L : ℕ} (hL : N ≤ L) :
    High m N (Jet.geom x N - Jet.geom x L) := by
  have hs := sum_range_add_sum_Ico (fun i => x^i) hL
  rw [Jet.geom,Jet.geom,← hs,sub_add_cancel_left]
  exact (sum _ _ fun i hi => (h.pow i).mono (by have := (mem_Ico.mp hi).1; omega)).neg

theorem var (j : Fin 16) (hj : a ≤ cost m (Finsupp.single j 1)) : High m a (X j : Ring K) := by
  intro u hu
  rw [coeff_X]
  split
  · subst u; omega
  · rfl

end High

/-- Multiplicative precision relative to the cost of an entry. -/
structure FluxStable (m N : ℕ) (a : ℤ) (x y : Ring K) : Prop where
  left : High m a x
  right : High m a y
  err : High m (N+a) (x-y)

namespace FluxStable
variable {N : ℕ}

theorem same (h : High m a x) : FluxStable m N a x x :=
  ⟨h,h,by rw [sub_self]; exact High.zero⟩

theorem mono (h : FluxStable m N a x y) (e : b ≤ a) : FluxStable m N b x y :=
  ⟨h.left.mono e,h.right.mono e,h.err.mono (by omega)⟩

theorem add (h : FluxStable m N a x y) (k : FluxStable m N a u v) : FluxStable m N a (x+u) (y+v) :=
  ⟨h.left.add k.left,h.right.add k.right, by rw [add_sub_add_comm]; exact h.err.add k.err⟩

theorem sub (h : FluxStable m N a x y) (k : FluxStable m N a u v) : FluxStable m N a (x-u) (y-v) :=
  ⟨h.left.sub k.left,h.right.sub k.right, by rw [sub_sub_sub_comm]; exact h.err.sub k.err⟩

theorem zero : FluxStable m N a (0 : Ring K) 0 := same High.zero
theorem one : FluxStable m N 0 (1 : Ring K) 1 := same High.one
theorem const (k : K[T;T⁻¹]) : FluxStable m N 0 (C k : Ring K) (C k) := same (High.c _)
theorem two : FluxStable m N 0 (2 : Ring K) 2 := by simpa only [map_ofNat] using const (m:=m) (N:=N) (2:K[T;T⁻¹])
theorem four : FluxStable m N 0 (4 : Ring K) 4 := by simpa only [map_ofNat] using const (m:=m) (N:=N) (4:K[T;T⁻¹])
theorem eight : FluxStable m N 0 (8 : Ring K) 8 := by simpa only [map_ofNat] using const (m:=m) (N:=N) (8:K[T;T⁻¹])

theorem neg (h : FluxStable m N a x y) : FluxStable m N a (-x) (-y) := by simpa using zero.sub h

theorem mul (h : FluxStable m N a x y) (k : FluxStable m N b u v) :
    FluxStable m N (a+b) (x*u) (y*v) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,?_⟩
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by ring]
  exact ((h.err.mul k.left).mono (by omega)).add ((h.right.mul k.err).mono (by omega))

theorem pow (h : FluxStable m N a x y) (i : ℕ) : FluxStable m N (a*i) (x^i) (y^i) := by
  induction i with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact one
  | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,pow_succ]; exact ih.mul h

theorem geom (h : High m 1 x) {L : ℕ} (hl : N ≤ L) :
    FluxStable m N 0 (Jet.geom x N) (Jet.geom x L) :=
  ⟨h.geom N,h.geom L,by rw [add_zero]; exact h.geom_sub hl⟩

end FluxStable

end Turns.Reversal.Straight.Infinity.Jet
