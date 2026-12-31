import Turns.CycleRowPack
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation of small cyclic walk rows

An atom of weight at most fourteen has d-degree at most seven and
c-degree at most fourteen. Work over the polynomial ring itself as the
coefficient domain, so each interpolation can use distinct polynomials
even though the ground field has only three elements.
-/

noncomputable section
namespace Turns.CycleRow
open Residue MvPolynomial
open CycleFinite (Exp weight term)

/-- Simultaneously replace c and d, fixing the other four variables. -/
def σCD (c d : Poly) : Poly →+* Poly :=
  eval₂Hom C fun
    | .c => c
    | .d => d
    | i => X i

/-- Replace d alone. -/
def σD (d : Poly) : Poly →+* Poly := σCD (X .c) d

@[simp] theorem σCD_a (c d : Poly) : σCD c d (X .a) = X .a := eval₂Hom_X' _ _ _
@[simp] theorem σCD_b (c d : Poly) : σCD c d (X .b) = X .b := eval₂Hom_X' _ _ _
@[simp] theorem σCD_x (c d : Poly) : σCD c d (X .x) = X .x := eval₂Hom_X' _ _ _
@[simp] theorem σCD_y (c d : Poly) : σCD c d (X .y) = X .y := eval₂Hom_X' _ _ _
@[simp] theorem σCD_c (c d : Poly) : σCD c d (X .c) = c := eval₂Hom_X' _ _ _
@[simp] theorem σCD_d (c d : Poly) : σCD c d (X .d) = d := eval₂Hom_X' _ _ _

@[simp] theorem σD_a (d : Poly) : σD d (X .a) = X .a := σCD_a _ _
@[simp] theorem σD_b (d : Poly) : σD d (X .b) = X .b := σCD_b _ _
@[simp] theorem σD_x (d : Poly) : σD d (X .x) = X .x := σCD_x _ _
@[simp] theorem σD_y (d : Poly) : σD d (X .y) = X .y := σCD_y _ _
@[simp] theorem σD_c (d : Poly) : σD d (X .c) = X .c := σCD_c _ _
@[simp] theorem σD_d (d : Poly) : σD d (X .d) = d := σCD_d _ _

@[simp] theorem σD_self : σD (X .d) = RingHom.id Poly := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact eval₂Hom_C _ _ _
  · intro i
    cases i <;> simp

/-- Lift to one polynomial variable with arbitrary paths for c and d. -/
def liftCD (u v : Polynomial Poly) : Poly →+* Polynomial Poly :=
  eval₂Hom (Polynomial.C.comp C) fun
    | .c => u
    | .d => v
    | i => Polynomial.C (X i)

theorem eval_liftCD (u v : Polynomial Poly) (t p : Poly) :
    (liftCD u v p).eval t = σCD (u.eval t) (v.eval t) p := by
  have h : (Polynomial.evalRingHom t).comp (liftCD u v) = σCD (u.eval t) (v.eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, liftCD, eval₂Hom_C,
        σCD, Polynomial.eval_C]
    · intro i
      cases i <;> simp [liftCD, Polynomial.coe_evalRingHom]
  exact DFunLike.congr_fun h p

private theorem degree_atom (u v : Polynomial Poly) (k : ℕ) (e : Exp) :
    (liftCD u v ((k : Poly) * term e)).natDegree ≤
      e.c * u.natDegree + e.d * v.natDegree := by
  simp only [term, map_mul, map_natCast, map_pow, liftCD, eval₂Hom_X']
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_natCast, Nat.zero_add]
  apply le_trans Polynomial.natDegree_mul_le
  apply Nat.add_le_add _ Polynomial.natDegree_pow_le
  apply le_trans Polynomial.natDegree_mul_le
  simp [Polynomial.natDegree_pow, ← map_pow, ← map_mul]

variable {B w n a b B' w' a' b' : ℕ} {p q : Poly}

theorem Valid.degree_lt (hp : Valid B w n a b p) (u v : Polynomial Poly)
    {r : ℕ} (hr : 0 < r)
    (h : ∀ e : Exp, weight e = n → e.c * u.natDegree + e.d * v.natDegree < r) :
    (liftCD u v p).natDegree < r := by
  obtain ⟨P,hP,-,-⟩ := hp
  induction hP with
  | zero => simpa only [map_zero, Polynomial.natDegree_zero] using hr
  | atom k e he => exact lt_of_le_of_lt (degree_atom u v k e) (h e he)
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h₁ h₂)

private theorem Valid.interpolate (hp : Valid B w n a b p) (hq : Valid B' w' n a' b' q)
    (u v : Polynomial Poly) {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ e : Exp, weight e = n → e.c * u.natDegree + e.d * v.natDegree < r)
    (f : Fin r → Poly) (hf : Function.Injective f)
    (h : ∀ i, σCD (u.eval (f i)) (v.eval (f i)) p = σCD (u.eval (f i)) (v.eval (f i)) q)
    (t : Poly) : σCD (u.eval t) (v.eval t) p = σCD (u.eval t) (v.eval t) q := by
  have he : liftCD u v p = liftCD u v q := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hf ?_ ?_
    · intro i
      simpa only [eval_liftCD] using h i
    · rw [Fintype.card_fin]
      exact max_lt (hp.degree_lt u v hr hdeg) (hq.degree_lt u v hr hdeg)
  rw [← eval_liftCD, ← eval_liftCD, he]

/-- The number of d-nodes only needs to exceed half the weight. -/
theorem Valid.interpolateD_weight {m : ℕ} (hp : Valid B w n a b p) (hq : Valid B' w' n a' b' q)
    (hn : n ≤ m) (Q : Fin (m/2+1) → Poly) (hQ : Function.Injective Q)
    (h : ∀ i, σD (Q i) p = σD (Q i) q) : p = q := by
  have he := hp.interpolate hq (Polynomial.C (X .c)) Polynomial.X
    (Nat.succ_pos (m/2)) (by
      intro e he
      unfold weight at he
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X,
        Nat.mul_zero, Nat.mul_one, Nat.zero_add]
      omega) Q hQ (by simpa only [Polynomial.eval_C, Polynomial.eval_X, σD] using h) (X .d)
  rw [Polynomial.eval_C, Polynomial.eval_X] at he
  change σD (X .d) p = σD (X .d) q at he
  simpa only [σD_self, RingHom.id_apply] using he

/-- Eight evaluations in d determine a row of weight at most fourteen. -/
theorem Valid.interpolateD (hp : Valid B w n a b p) (hq : Valid B' w' n a' b' q)
    (hn : n ≤ 14) (Q : Fin 8 → Poly) (hQ : Function.Injective Q)
    (h : ∀ i, σD (Q i) p = σD (Q i) q) : p = q :=
  hp.interpolateD_weight hq hn Q hQ h

/-- Fifteen evaluations in c for each of eight evaluations in d suffice. -/
theorem Valid.interpolateCD (hp : Valid B w n a b p) (hq : Valid B' w' n a' b' q)
    (hn : n ≤ 14) (Q : Fin 8 → Poly) (hQ : Function.Injective Q)
    (L : Fin 15 → Poly) (hL : Function.Injective L)
    (h : ∀ i j, σCD (L j) (Q i) p = σCD (L j) (Q i) q) : p = q := by
  apply hp.interpolateD hq hn Q hQ
  intro i
  have he := hp.interpolate hq Polynomial.X (Polynomial.C (Q i))
    (by decide : 0 < 15) (by
      intro e he
      unfold weight at he
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X,
        Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      omega) L hL (by simpa only [Polynomial.eval_C, Polynomial.eval_X] using h i) (X .c)
  simpa only [Polynomial.eval_X, Polynomial.eval_C, σD] using he

end Turns.CycleRow
