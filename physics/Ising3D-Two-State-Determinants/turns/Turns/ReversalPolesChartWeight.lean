import Turns.ReversalPolesChartData

/-!
# Homogeneity of the concrete rows used at r = 0

The sparse rows are independently checked for weight so the implication
from their common zero set to the first stratum requires no assumption
about auxiliary orders or about the other chart.
-/
noncomputable section
namespace Turns.Reversal.Poles.Finite
open MvPolynomial
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def deg (a b r d e g h i _ : ℕ) : ℕ :=
  a+b+r+2*d+2*e+2*g+2*h+2*i

theorem mono_weight (a b r d e g h i c : ℕ) :
    IsWeightedHomogeneous weight (mono a b r d e g h i c) (deg a b r d e g h i c) := by
  have hc := isWeightedHomogeneous_C weight (c : ZMod 3)
  rw [map_natCast] at hc
  have x := isWeightedHomogeneous_X (ZMod 3) weight
  have h1 := ((hc.mul ((x 0).pow a)).mul ((x 1).pow b)).mul ((x 2).pow r)
  have h2 := ((h1.mul ((x 3).pow d)).mul ((x 4).pow e)).mul ((x 5).pow g)
  have h3 := (h2.mul ((x 6).pow h)).mul ((x 7).pow i)
  simpa [weight,smul_eq_mul,deg,mono,Nat.mul_comm _ 2] using h3

theorem polynomial_weight (xs : List ℕ) (n : ℕ)
    (hc : xs.all (fun x => decode deg x == n) = true) :
    IsWeightedHomogeneous weight (polynomial xs) n := by
  induction xs with
  | nil => exact isWeightedHomogeneous_zero (ZMod 3) weight n
  | cons u tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
    have hu : IsWeightedHomogeneous weight (decode mono u) (decode deg u) :=
      mono_weight _ _ _ _ _ _ _ _ _
    rw [hc.1] at hu
    exact hu.add (ih hc.2)

theorem fourth_weight : IsWeightedHomogeneous weight fourth 4 := by
  have x := isWeightedHomogeneous_X (ZMod 3) weight
  have h1 := (((x 1).pow 4).add ((x 2).pow 4)).add (((x 2).pow 2).mul (x 3))
  have h2 := (h1.sub (((x 1).pow 2).mul (x 4))).add (((x 2).pow 2).mul (x 4))
  exact ((h2.sub ((x 4).pow 2)).sub ((x 6).pow 2)).sub ((x 7).pow 2)

theorem sixth_weight : IsWeightedHomogeneous weight sixth 2 := by
  have x := isWeightedHomogeneous_X (ZMod 3) weight
  exact ((x 7).sub ((x 1).pow 2)).sub (x 4)

def concrete : ℕ → Poly
  | 8 => polynomial F8
  | 10 => polynomial F10
  | 12 => polynomial F12
  | 14 => polynomial F14
  | 16 => polynomial F16
  | 20 => polynomial F20
  | 24 => polynomial F24
  | 30 => polynomial F30
  | _ => 0

theorem concrete_archive : ArchiveRows concrete :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem split_orders {n : ℕ} (hn : active n) (he : n ≠ 18) :
    n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨
    n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 := by
  unfold active at hn
  omega

theorem restrict_archive {K : Type*} [Field K] [CharP K 3] {p : Pt K} {R : ℕ → Poly}
    (ho : Ordinary R p) (h : ArchiveRows R) : Ordinary concrete p := by
  intro n hn he
  specialize ho n hn he
  rcases split_orders hn he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ho
  · exact ho
  · rw [h.row8] at ho; exact ho
  · rw [h.row10] at ho; exact ho
  · rw [h.row12] at ho; exact ho
  · rw [h.row14] at ho; exact ho
  · rw [h.row16] at ho; exact ho
  · rw [h.row20] at ho; exact ho
  · exact map_zero _
  · rw [h.row24] at ho; exact ho
  · exact map_zero _
  · exact map_zero _
  · rw [h.row30] at ho; exact ho

theorem concrete_homogeneous : OrdinaryHomogeneous concrete := by
  intro n hn he
  rcases split_orders hn he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fourth_weight
  · exact sixth_weight
  · exact polynomial_weight F8 8 (by decide +kernel)
  · exact polynomial_weight F10 10 (by decide +kernel)
  · exact polynomial_weight F12 4 (by decide +kernel)
  · exact polynomial_weight F14 14 (by decide +kernel)
  · exact polynomial_weight F16 16 (by decide +kernel)
  · exact polynomial_weight F20 20 (by decide +kernel)
  · exact isWeightedHomogeneous_zero (ZMod 3) weight _
  · exact polynomial_weight F24 8 (by decide +kernel)
  · exact isWeightedHomogeneous_zero (ZMod 3) weight _
  · exact isWeightedHomogeneous_zero (ZMod 3) weight _
  · exact polynomial_weight F30 10 (by decide +kernel)

end Turns.Reversal.Poles.Finite
