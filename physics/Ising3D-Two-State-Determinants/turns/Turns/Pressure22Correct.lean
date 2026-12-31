import Turns.Pressure22Ops
import Turns.Pressure22TableStrip

/-!
# Correctness of the compressed transfer

Only masks with even parity are needed to evaluate the final empty mask.
A horizontal edge toggles two bits, preserving this invariant, and a
vertical edge updates the weight without changing any bits.
-/

namespace Turns.Pressure.Ternary
open Packed Ising3D Polynomial

private def Table (W Z n x : ℕ) (H : Finset Site → Poly) : Prop :=
  ∀ i, Valid n i → Fits (lane 69 (i % 2^n) x) (H (maskSet W Z i))

variable {W Z n x : ℕ} {H : Finset Site → Poly}

private theorem initial (hn : W*Z = n+1) :
    Table W Z n 1 (polyVec W Z 0) := by
  intro i hi
  rw [polyVec_zero]
  by_cases h : i = 0
  · subst i
    rw [maskSet_zero, ite_eq_left rfl, Nat.zero_mod]
    exact Fits.one
  · have h' : maskSet W Z i ≠ ∅ :=
      fun hs ↦ h (eq_zero_of_maskSet_eq_empty (by rw [hn]; exact hi.1) hs)
    have he : i % 2^n ≠ 0 := fun he ↦ h (hi.zero he)
    have ht : 1 < 2^((69+1)*(i%2^n)) :=
      Nat.one_lt_two_pow (Nat.mul_ne_zero (by decide) he)
    rw [ite_eq_right h', lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ht, Nat.zero_mod]
    exact Fits.zero

private theorem across (hn : W*Z = n+1) (h : Table W Z n x H) :
    Table W Z n (vertical n x) (fun T => X ^ T.card * H T) := by
  intro i hi
  dsimp only
  rw [card_maskSet, hn]
  exact Fits.vertical hi (h i hi)

private theorem insert (hn : W*Z = n+1) (h : Table W Z n x H)
    {b : Bond} (hb : b ∈ bonds (crossSection W Z)) :
    Table W Z n (edge n (siteIdx Z b.1) (siteIdx Z (b.1 + unitVec b.2)) x) (bondOp b H) := by
  have hb' := Finset.mem_filter.mp hb
  have h₁ := siteIdx_lt (Finset.mem_product.mp hb'.1).1
  have h₂ := siteIdx_lt hb'.2
  rw [hn] at h₁ h₂
  intro i hi
  rw [bondOp, ← maskSet_xor_bond hb]
  exact Fits.edge h₁ h₂ (h i hi) (h _ (hi.toggles h₁ h₂))

private theorem fold (hn : W*Z = n+1) (h : Table W Z n x H)
    (bs : List Bond) (hb : ∀ b ∈ bs, b ∈ bonds (crossSection W Z)) :
    Table W Z n ((bs.map (bondTriple (fun _ => 1) Z)).foldl (fun y e ↦ edge n e.2.1 e.2.2 y) x)
      (bs.foldl (fun G b ↦ bondOp b G) H) := by
  induction bs generalizing x H with
  | nil => exact h
  | cons b bs ih =>
    exact ih (insert hn h (hb _ List.mem_cons_self))
      (fun _ hm => hb _ (List.mem_cons_of_mem b hm))

private theorem layers (hn : W*Z = n+1) (L : ℕ) :
    Table W Z n ((step W Z)^[L] 1) (polyVec W Z L) := by
  induction L with
  | zero => exact initial hn
  | succ L ih =>
    have h := fold hn (across hn ih) (stripBondList W Z)
      (fun b hb ↦ toFinset_stripBondList W Z ▸ List.mem_toFinset.mpr hb)
    intro i hi
    rw [Function.iterate_succ_apply', step, show W*Z-1=n by omega,
      layerBonds_eq_map W Z (fun _ => 1),
      polyVec_succ _ _ _ _ (maskSet_subset W Z i)]
    exact h i hi

/-- The empty-mask coefficient of degree `2*j` agrees modulo three with
the number of even subgraphs of that size in the actual free box. -/
theorem read_result (L W Z j : ℕ) (hw : 0 < W*Z) (hj : j ≤ 11) :
    read (result L W Z) j = isoCount L W Z j % 3 := by
  have h := layers (W:=W) (Z:=Z) (n:=W*Z-1) (by omega) L 0 ⟨Nat.two_pow_pos _, parity_zero _⟩
  rw [Nat.zero_mod, maskSet_zero] at h
  have hc := h.2 (2*j) (by omega)
  rw [polyVec_count] at hc
  have hm := congrArg ZMod.val hc
  rw [val, ZMod.val_natCast, ZMod.val_natCast, digit, ← mul_assoc] at hm
  rw [read, result, Nat.shiftRight_eq_div_pow]
  exact hm

end Turns.Pressure.Ternary
