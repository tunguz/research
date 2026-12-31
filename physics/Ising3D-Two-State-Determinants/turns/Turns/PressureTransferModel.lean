import Turns.PressureTransferDigits
import Turns.PressureTransferShell
import Turns.PressureTransferLog
import Ising.Shared.Lattice.Series.HtFreeEnergySymm

/-!
# Computing cubic pressure coefficients by isotropic transfer

Reordering box sides leaves each coefficient unchanged. Transfer along the
longest side minimizes the number of sites in each cross-section.
-/

namespace Turns.Pressure
open Ising3D

/-- Sort the side lengths in descending order by three comparisons. -/
def sortedCount (L W Z : ℕ) : ℕ → ℕ :=
  let a := max L W
  let b := min L W
  let c := max b Z
  isoCount (max a c) (min a c) (min b Z)

/-- Integer computation of `n [t^(2n)] F₃(t)`. -/
def transfer (n : ℕ) : ℤ :=
  shellSum n fun L W Z ↦ boxLogScaled n (sortedCount L W Z)

private theorem isoPoly_perm (m : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    isoPoly (bonds (box (fun d ↦ m (σ.symm d)))) = isoPoly (bonds (box m)) := by
  rw [← image_permBond_bonds_box, isoPoly, isoPoly, evenSubsets_image_permBond]
  have hi := Function.LeftInverse.injective (permBond_symm_permBond σ)
  rw [Finset.sum_image fun E _ F _ h ↦ Finset.image_injective hi h]
  exact Finset.sum_congr rfl fun E _ ↦ by rw [Finset.card_image_of_injective _ hi]

private theorem swap01 (x y z : ℕ) :
    isoCount (max x y) (min x y) z = isoCount x y z := by
  rcases le_total y x with h | h
  · rw [max_eq_left h, min_eq_right h]
  rw [max_eq_right h, min_eq_left h]
  funext i
  apply Nat.cast_injective (R := ℤ)
  rw [← isoCount_eq, ← isoCount_eq]
  have hpm : (fun d ↦ ![x,y,z] ((Equiv.swap (0 : Fin 3) 1).symm d)) = ![y,x,z] := by
    funext d
    fin_cases d <;> rfl
  rw [← hpm, isoPoly_perm]

private theorem swap12 (x y z : ℕ) :
    isoCount x (max y z) (min y z) = isoCount x y z := by
  rcases le_total z y with h | h
  · rw [max_eq_left h, min_eq_right h]
  rw [max_eq_right h, min_eq_left h]
  funext i
  apply Nat.cast_injective (R := ℤ)
  rw [← isoCount_eq, ← isoCount_eq]
  have hpm : (fun d ↦ ![x,y,z] ((Equiv.swap (1 : Fin 3) 2).symm d)) = ![x,z,y] := by
    funext d
    fin_cases d <;> rfl
  rw [← hpm, isoPoly_perm]

theorem sortedCount_eq (L W Z : ℕ) : sortedCount L W Z = isoCount L W Z := by
  unfold sortedCount
  dsimp only
  rw [swap01, swap12, swap01]

theorem transfer_eq (n : ℕ) (hn : 0 < n) :
    (n : ℚ) * PowerSeries.coeff (2 * n) cubAB_F3 = (transfer n : ℚ) := by
  apply shell_coeff n hn
  intro L W Z
  rw [sortedCount_eq]
  exact boxLogScaled_eq n _ _ (isoCount_eq L W Z)

end Turns.Pressure
