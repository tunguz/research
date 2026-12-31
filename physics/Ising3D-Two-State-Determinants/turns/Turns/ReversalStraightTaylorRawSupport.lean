import Turns.ReversalStraightTaylorRaw

/-!
# Support of the all-active raw determinant and logarithm

The all-active formula has no W variables. Every occurrence of the
reciprocal variable X₆ is paired with X₅ in the product a = X₅ X₆.
These two restrictions are preserved by the finite logarithm.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open MvPolynomial Finset Tensor
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

def FlatSupported (f : Ring K) : Prop :=
  ∀ u, ¬((∀ j, u (wi j) = 0) ∧ u 6 ≤ u 5) → f.coeff u = 0

namespace FlatSupported
variable {x y : Ring K}

theorem zero : FlatSupported (0 : Ring K) := fun _ _ => rfl

theorem c (k : K[T;T⁻¹]) : FlatSupported (C k : Ring K) := by
  intro u hu
  rw [coeff_C]
  split
  · subst u
    exact (hu (by simp)).elim
  · rfl

theorem one : FlatSupported (1 : Ring K) := by simpa using c (1 : K[T;T⁻¹])

theorem two : FlatSupported (2 : Ring K) := by simpa only [map_ofNat] using c (2 : K[T;T⁻¹])

theorem add (h : FlatSupported x) (k : FlatSupported y) : FlatSupported (x+y) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h _ hu, k _ hu, add_zero]

theorem sub (h : FlatSupported x) (k : FlatSupported y) : FlatSupported (x-y) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h _ hu, k _ hu, sub_zero]

theorem neg (h : FlatSupported x) : FlatSupported (-x) := by simpa using zero.sub h

theorem mul (h : FlatSupported x) (k : FlatSupported y) : FlatSupported (x*y) := by
  intro u hu
  rw [coeff_mul]
  refine sum_eq_zero fun i hi => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi] at hu
  by_cases h₁ : (∀ j, i.1 (wi j) = 0) ∧ i.1 6 ≤ i.1 5
  · have h₂ : ¬((∀ j, i.2 (wi j) = 0) ∧ i.2 6 ≤ i.2 5) := by
      intro h₂
      exact hu ⟨fun j => by simp [h₁.1, h₂.1], Nat.add_le_add h₁.2 h₂.2⟩
    rw [k _ h₂, mul_zero]
  · rw [h _ h₁, zero_mul]

theorem pow (h : FlatSupported x) (n : ℕ) : FlatSupported (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ring K)
    (h : ∀ i ∈ s, FlatSupported (f i)) : FlatSupported (∑ i ∈ s, f i) := by
  intro u hu
  rw [coeff_sum]
  exact sum_eq_zero fun i hi => h i hi _ hu

theorem var (i : Fin 16) (hi : i.val < 6 ∨ 10 ≤ i.val) : FlatSupported (X i : Ring K) := by
  intro u hu
  rw [coeff_X]
  split
  · subst u
    apply (hu _).elim
    constructor
    · intro j
      rw [Finsupp.single_apply, ite_eq_right]
      simp only [wi, ne_eq, Fin.ext_iff]
      omega
    · rw [Finsupp.single_apply, ite_eq_right (show i ≠ 6 by omega)]
      exact Nat.zero_le _
  · rfl

theorem aux : FlatSupported (X 5 * X 6 : Ring K) := by
  intro u hu
  rw [show X 5 * X 6 = (monomial (Finsupp.single 5 1 + Finsupp.single 6 1) 1 : Ring K) by
    rw [X, X, monomial_mul_monomial, mul_one], coeff_monomial]
  split
  · subst u
    apply (hu _).elim
    constructor
    · intro j
      fin_cases j <;> simp [wi, Finsupp.single_apply]
    · simp [Finsupp.single_apply]
  · rfl

theorem w (N : ℕ) (j : Fin 3) : FlatSupported (axis K 3 N j).w := by
  rw [axis, ite_eq_left j.isLt]
  exact (one.add aux).sub (var (vi j) (by simp only [vi]; omega))

theorem z (N : ℕ) (j : Fin 3) : FlatSupported (axis K 3 N j).z := by
  rw [axis, ite_eq_left j.isLt]
  exact var (zi j) (by simp only [zi]; omega)

theorem phase (N : ℕ) (j : Fin 3) : FlatSupported (Tensor.phase (axis K 3 N j)) :=
  (((w N j).sub two).pow 2).mul (z N j)

theorem determinant (N : ℕ) : FlatSupported (raw K 3 N) := by
  have hρ := var (K:=K) 5 (by decide)
  have hp := var (K:=K) 0 (by decide)
  have hE := var (K:=K) 1 (by decide)
  have hB := var (K:=K) 3 (by decide)
  have hq := var (K:=K) 4 (by decide)
  have hℓ := (var (K:=K) 2 (by decide)).sub (two.mul hq)
  have hy := c (Y K)
  have hh (j : Fin 3) : FlatSupported (rawH (data K) (axis K 3 N j) (C (Y K))) :=
    (one.add (hy.mul (hρ.sub (w N j)))).add (hy.mul
      (((hp.add ((two.mul hρ).mul hE)).mul (phase N j)).sub (two.mul hp)))
  have hf (j : Fin 3) : FlatSupported (rawF (data K) (axis K 3 N j) (C (Y K))) :=
    ((one.add (hy.mul (hρ.sub (w N j)))).add (hy.mul ((hB.mul (w N j)).add hℓ))).add
      (hy.mul ((((hp.add hq).add (hρ.mul hE)).mul (phase N j)).sub
        ((two.mul hp).add (two.mul hq))))
  have hc (j k : Fin 3) :
      FlatSupported (-(rawPair (data K) (axis K 3 N j) (axis K 3 N k) (C (Y K)))) :=
    ((hy.pow 2).mul ((hE.mul ((one.sub aux).pow 2)).mul
      ((((w N j).sub (w N k)).pow 2).mul ((z N j).mul (z N k))))).neg
  have a := hh 0
  have b := hh 1
  have d := hh 2
  have p := (hf 0).sub a
  have q := (hf 1).sub b
  have r := (hf 2).sub d
  have g₀ := ((a.mul b).mul d).sub ((a.mul q).mul r)
  have g₁ := (g₀.sub ((b.mul r).mul p)).sub ((d.mul p).mul q)
  have g₂ := g₁.sub (((two.mul p).mul q).mul r)
  have g₃ := g₂.add ((hc 0 1).mul (d.add r))
  exact (g₃.add ((hc 1 2).mul (a.add p))).add ((hc 2 0).mul (b.add q))

theorem logarithm [Algebra ℚ K] (N : ℕ) : FlatSupported (rawLog K 3 N) :=
  sum _ _ fun _ _ => (c _).mul ((one.sub (determinant N)).pow _)

end FlatSupported

theorem rawLog_support (K : Type*) [CommRing K] [Algebra ℚ K] (N : ℕ) {u : Index}
    (hu : u ∈ (rawLog K 3 N).coeff.support) : (∀ j, u (wi j) = 0) ∧ u 6 ≤ u 5 := by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hu) (FlatSupported.logarithm N u h)

end Turns.Reversal.Straight.Infinity.Jet
