import Turns.SpinPauli
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Ring

/-!
# Reduction of spinor turns

For two sets of coefficients with the same diagonal entries and the same product
of off-diagonal entries in the projector expansion, every cyclic word has the
same trace. The argument keeps a common matrix factor for each pair of boundary
labels of an open path. It uses no division by a switch weight, so it includes
the case where just one of the two original switch weights vanishes.
-/

noncomputable section

namespace Turns.Spin

/-- The ordered perpendicular turn. The formula makes sense on any two rays. -/
def turn (b x y w : ℂ) (u v : Ray) : Mat :=
  b • (1 : Mat) + x • U u + y • U v + w • (U u * U v)

/-- Coefficient of the projector pair with eigenvalues `i s`, `i r`. -/
def coeff (b x y w : ℂ) (s r : Bool) : ℂ :=
  b + x * eig s + y * eig r + w * eig s * eig r

theorem project_turn (b x y w : ℂ) (u v : Ray) (s r : Bool) :
    P u s * turn b x y w u v * P v r =
      coeff b x y w s r • (P u s * P v r) := by
  simp only [turn, coeff, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, add_smul, P_U, ← mul_assoc, smul_smul]
  simp only [mul_assoc (P u s) (U v), U_P, Matrix.mul_smul, smul_smul]

private theorem double_resolution (u v : Ray) (X : Mat) :
    X = ∑ s, ∑ r, P u s * X * P v r := by
  simp only [Fintype.sum_bool, ← mul_add, P_sum, mul_one, ← add_mul, one_mul]

/-- Two resolutions of the identity give the projector decomposition of a turn. -/
theorem turn_decomposition (b x y w : ℂ) (u v : Ray) :
    turn b x y w u v =
      ∑ s, ∑ r, coeff b x y w s r • (P u s * P v r) := by
  simpa only [project_turn] using double_resolution u v (turn b x y w u v)

/-- Straight steps have weight `a`, reversals have weight zero. -/
def block (a b x y w : ℂ) (u v : Ray) : Mat :=
  if u = v then a • (1 : Mat)
  else if u.1 = v.1 then 0
  else turn b x y w u v

/-- Product of transfers along `u → ... → v`, with the interior rays given by the list. -/
def chain {R : Type*} [Semiring R] (T : Ray → Ray → Matrix (Fin 2) (Fin 2) R)
    (u v : Ray) : List Ray → Matrix (Fin 2) (Fin 2) R
  | [] => T u v
  | z :: zs => T u z * chain T z v zs

/-- Only the off-diagonal coefficients are singled out. A diagonal coefficient
is part of the common factor. -/
private def switch (k : Bool → Bool → ℂ) (s r : Bool) : ℂ :=
  if s = r then 1 else k s r

private def Paired (k l : Bool → Bool → ℂ) (s r : Bool) (X Y : Mat) : Prop :=
  ∃ Z : Mat, X = switch k s r • Z ∧ Y = switch l s r • Z

variable {k l : Bool → Bool → ℂ} {s t r : Bool} {X X' Y Y' : Mat}

private theorem Paired.add (h : Paired k l s r X Y) (h' : Paired k l s r X' Y') :
    Paired k l s r (X + X') (Y + Y') := by
  obtain ⟨Z, rfl, rfl⟩ := h
  obtain ⟨Z', rfl, rfl⟩ := h'
  exact ⟨Z + Z', (smul_add ..).symm, (smul_add ..).symm⟩

/-- Either an intermediate label repeats a boundary label, or two opposite
switches occur and contribute the same scalar in the two products. -/
private theorem Paired.mul
    (hprod : ∀ s r, s ≠ r → k s r * k r s = l s r * l r s)
    (h : Paired k l s t X Y) (h' : Paired k l t r X' Y') :
    Paired k l s r (X * X') (Y * Y') := by
  obtain ⟨Z, rfl, rfl⟩ := h
  obtain ⟨Z', rfl, rfl⟩ := h'
  by_cases hst : s = t
  · subst t
    exact ⟨Z * Z', by simp [switch]⟩
  by_cases htr : t = r
  · subst t
    exact ⟨Z * Z', by simp [switch]⟩
  have hsr : s = r := (Bool.eq_not_of_ne hst).trans (Bool.eq_not_of_ne (Ne.symm htr)).symm
  subst r
  refine ⟨(k s t * k t s) • (Z * Z'), ?_, ?_⟩ <;>
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] <;>
    simp [switch, hst, htr, hprod s t hst]

private theorem paired_block (a : ℂ) {b x y w b' x' y' w' : ℂ}
    (hdiag : ∀ s, coeff b x y w s s = coeff b' x' y' w' s s)
    (u v : Ray) (s r : Bool) :
    Paired (coeff b x y w) (coeff b' x' y' w') s r
      (P u s * block a b x y w u v * P v r)
      (P u s * block a b' x' y' w' u v * P v r) := by
  by_cases huv : u = v
  · subst v
    by_cases hsr : s = r
    · subst r
      exact ⟨a • P u s, by simp [block, switch, P_mul]⟩
    · exact ⟨0, by simp [block, P_mul, hsr]⟩
  by_cases haxis : u.1 = v.1
  · exact ⟨0, by simp [block, huv, haxis]⟩
  simp only [block, ite_eq_right huv, ite_eq_right haxis, project_turn]
  by_cases hsr : s = r
  · subst r
    exact ⟨coeff b x y w s s • (P u s * P v s), by simp [switch, hdiag]⟩
  · exact ⟨P u s * P v r, by simp [switch, hsr]⟩

private theorem split_product (A B : Mat) (z : Ray) :
    A * B = (A * P z true) * (P z true * B) + (A * P z false) * (P z false * B) := by
  have reduce (s : Bool) : (A * P z s) * (P z s * B) = A * P z s * B := by
    rw [← mul_assoc, mul_assoc A, P_mul, ite_eq_left rfl]
  rw [reduce, reduce, ← add_mul, ← mul_add, P_sum, mul_one]

private theorem split_chain (A B : Mat) (u z v : Ray) (s r : Bool) :
    P u s * (A * B) * P v r =
      (P u s * A * P z true) * (P z true * B * P v r) +
      (P u s * A * P z false) * (P z false * B * P v r) := by
  rw [← mul_assoc, mul_assoc (P u s * A), split_product _ _ z]
  simp only [mul_assoc]

private theorem paired_chain (a : ℂ) {b x y w b' x' y' w' : ℂ}
    (hdiag : ∀ s, coeff b x y w s s = coeff b' x' y' w' s s)
    (hprod : ∀ s r, s ≠ r → coeff b x y w s r * coeff b x y w r s =
      coeff b' x' y' w' s r * coeff b' x' y' w' r s)
    (u v : Ray) (zs : List Ray) (s r : Bool) :
    Paired (coeff b x y w) (coeff b' x' y' w') s r
      (P u s * chain (block a b x y w) u v zs * P v r)
      (P u s * chain (block a b' x' y' w') u v zs * P v r) := by
  induction zs generalizing u s with
  | nil => exact paired_block a hdiag u v s r
  | cons z zs ih =>
    rw [chain, chain, split_chain _ _ _ z, split_chain _ _ _ z]
    exact Paired.add
      (Paired.mul hprod (paired_block a hdiag u z s true) (ih z true))
      (Paired.mul hprod (paired_block a hdiag u z s false) (ih z false))

private theorem trace_resolution (u : Ray) (A : Mat) :
    A.trace = ∑ s, (P u s * A * P u s).trace := by
  simp only [Fintype.sum_bool, Matrix.trace_mul_cycle (P u _) A,
    P_mul, ite_true, ← Matrix.trace_add, ← add_mul, P_sum, one_mul]

/-- The three coefficient invariants suffice for every cyclic word, whether
or not the corresponding steps have total displacement zero. -/
theorem trace_eq_of_coeff (a : ℂ) {b x y w b' x' y' w' : ℂ}
    (hdiag : ∀ s, coeff b x y w s s = coeff b' x' y' w' s s)
    (hprod : coeff b x y w true false * coeff b x y w false true =
      coeff b' x' y' w' true false * coeff b' x' y' w' false true)
    (u : Ray) (zs : List Ray) :
    (chain (block a b x y w) u u zs).trace =
      (chain (block a b' x' y' w') u u zs).trace := by
  have hpair (s r : Bool) (h : s ≠ r) : coeff b x y w s r * coeff b x y w r s =
      coeff b' x' y' w' s r * coeff b' x' y' w' r s := by
    cases s <;> cases r
    · exact (h rfl).elim
    · rw [mul_comm, hprod, mul_comm]
    · exact hprod
    · exact (h rfl).elim
  conv_lhs => rw [trace_resolution u]
  conv_rhs => rw [trace_resolution u]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨Z, hX, hY⟩ := paired_chain a hdiag hpair u u zs s s
  rw [hX, hY]
  simp [switch]

theorem coeff_diag (b x y w : ℂ) (s : Bool) :
    coeff b x y w s s = b - w + (x + y) * eig s := by
  rw [coeff, mul_assoc w, eig_sq]
  ring

theorem coeff_product (b x y w : ℂ) :
    coeff b x y w true false * coeff b x y w false true =
      (b + w) ^ 2 + (x - y) ^ 2 := by
  simp only [coeff, eig, ite_true, Bool.false_eq_true, ite_false,
    mul_assoc w, mul_neg, neg_mul, Complex.I_mul_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The normalized parameters give the same off-diagonal entry in both positions. -/
theorem coeff_switch (m n d : ℂ) {s r : Bool} (h : s ≠ r) :
    coeff (m + d) n n (d - m) s r = 2 * d := by
  cases s <;> cases r <;>
    simp [coeff, eig, mul_assoc (d - m), Complex.I_mul_I] at h ⊢ <;> ring

/-- Normal form of the transfer blocks. -/
def reduced (a m n d : ℂ) : Ray → Ray → Mat :=
  block a (m + d) n n (d - m)

theorem reduced_turn (a m n d : ℂ) (u v : Ray) (h : u.1 ≠ v.1) :
    reduced a m n d u v =
      (m + d) • (1 : Mat) + n • (U u + U v) + (d - m) • (U u * U v) := by
  have huv : u ≠ v := fun h' => h (congrArg Prod.fst h')
  simp [reduced, block, turn, h, huv, smul_add, add_assoc]

/-- Reduction holds for *every* square root, including zero. -/
theorem trace_reduction (a b x y w d : ℂ)
    (hd : d ^ 2 = ((b + w) ^ 2 + (x - y) ^ 2) / 4) (u : Ray) (zs : List Ray) :
    (chain (block a b x y w) u u zs).trace =
      (chain (reduced a ((b - w) / 2) ((x + y) / 2) d) u u zs).trace := by
  apply trace_eq_of_coeff
  · intro s
    rw [coeff_diag, coeff_diag]
    ring
  · rw [coeff_product, coeff_product]
    calc
      _ = 4 * d ^ 2 := by rw [hd]; ring
      _ = _ := by ring

/-- A single choice of `d` works simultaneously for all words and lengths. -/
theorem exists_reduction (a b x y w : ℂ) :
    ∃ d : ℂ, d ^ 2 = ((b + w) ^ 2 + (x - y) ^ 2) / 4 ∧
      ∀ u zs, (chain (block a b x y w) u u zs).trace =
        (chain (reduced a ((b - w) / 2) ((x + y) / 2) d) u u zs).trace := by
  have hd := Complex.cpow_nat_inv_pow (((b + w) ^ 2 + (x - y) ^ 2) / 4) (n := 2) (by decide)
  exact ⟨_, hd, trace_reduction a b x y w _ hd⟩

theorem trace_reduced_neg_d (a m n d : ℂ) (u : Ray) (zs : List Ray) :
    (chain (reduced a m n (-d)) u u zs).trace = (chain (reduced a m n d) u u zs).trace := by
  apply trace_eq_of_coeff
  · intro s
    rw [coeff_diag, coeff_diag]
    ring
  · rw [coeff_product, coeff_product]
    ring

theorem rev_rev (u : Ray) : rev (rev u) = u := by simp [rev]

/-- Negating every ray exchanges `n` and `-n`. -/
theorem reduced_rev (a m n d : ℂ) (u v : Ray) :
    reduced a m n d (rev u) (rev v) = reduced a m (-n) d u v := by
  have h : rev u = rev v ↔ u = v := (Function.Involutive.injective rev_rev).eq_iff
  have hf (z : Ray) : (rev z).1 = z.1 := rfl
  simp [reduced, block, h, hf, turn]

theorem chain_reduced_rev (a m n d : ℂ) (u v : Ray) (zs : List Ray) :
    chain (reduced a m n d) (rev u) (rev v) (zs.map rev) =
      chain (reduced a m (-n) d) u v zs := by
  induction zs generalizing u with
  | nil => exact reduced_rev a m n d u v
  | cons z zs ih => rw [List.map_cons, chain, chain, reduced_rev, ih]

end Turns.Spin
