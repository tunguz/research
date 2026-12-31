import Turns.ReversalSharedPack
import Turns.ReversalSharedRec
import Turns.ReversalFirstBound

/-!
# Exact integer certificates for the shared-eigenvalue case

The residual check consists only of closed integer equalities. Lifting them
by signed Kronecker substitution proves every required polynomial identity
in characteristic zero, including the integral scaling and boundary terms.
The computation itself remains a separate premise.
-/
noncomputable section
namespace Turns.Reversal.Shared.Packing

def Entry (k : ℕ) : Prop := root k = packed k

instance (k : ℕ) : Decidable (Entry k) := inferInstanceAs (Decidable (root k = packed k))

theorem Entry.row {R : Type*} [CommRing R] {k : ℕ}
    (hc : Entry k) (hk : k ≤ 16) (x r b j : R) :
    val 1 x r b (j+2*b*r) (2*k+4) = ((Ub.raw k).map (fun m =>
      (m.c : R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum := by
  have h := (good_val x r b j k hk).sub (good_row x r b j k hk)
  rw [← root_eq k hk] at h
  exact sub_eq_zero.mp (h.exact_zero le_rfl (by decide) (sub_eq_zero.mpr hc))

private theorem int_eq {d C p u : ℤ}
    (h : Good base (base^37) (base^1369) (base^50653) d C p u) : p = u := by
  induction h with
  | zero => rfl
  | mono a e k l z _ _ _ _ _ =>
    simp only [code, Int.cast_id, pow_add, pow_mul]
  | add _ _ h1 h2 => rw [h1,h2]

/-- Smaller-radix computations can certify the same entries. -/
theorem Entry.of_row {k : ℕ} (hk : k ≤ 16)
    (h : ∀ x r b j : ℤ, val 1 x r b (j+2*b*r) (2*k+4) =
      ((Ub.raw k).map (fun m =>
        (m.c : ℤ) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum) :
    Entry k := by
  unfold Entry
  rw [root_eq k hk, h]
  exact (int_eq (good_row base (base^37) (base^1369) (base^50653) k hk)).symm

open MvPolynomial in
theorem Entry.of_cleared {k : ℕ} (hk : k ≤ 16)
    (h : cleared (X 0) (X 1) (X 2) (X 3) (X 4) k) : Entry k := by
  apply Entry.of_row hk
  intro x r b j
  let f : TableRing →+* ℤ := eval₂Hom (Int.castRingHom ℤ) ![1,x,b,r,j+2*b*r]
  unfold cleared at h
  have he := congrArg f h
  rw [map_val, map_one, map_mul, map_mul, map_mul, map_mul, map_mul, map_homEval] at he
  simp only [map_pow, f, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one, one_mul] at he
  change val 1 x r b (j+2*b*r) (2*k+4) = homEval 1 x b r (j+2*b*r) k at he
  rw [he, homEval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp [term]

def Checks : Prop := ∀ k, 2 ≤ k → k ≤ 16 → Entry k

theorem Checks.higher (h : Checks) : HigherRows :=
  rows_hom fun k h2 hk => (h k h2 hk).row hk

theorem checks_iff : Checks ↔ HigherRows :=
  ⟨Checks.higher, fun h k h2 hk => Entry.of_cleared hk (h k h2 hk)⟩

theorem Checks.tables {K : Type*} [NormedField K] (h : Checks) : Tables K :=
  h.higher.tables

end Turns.Reversal.Shared.Packing
