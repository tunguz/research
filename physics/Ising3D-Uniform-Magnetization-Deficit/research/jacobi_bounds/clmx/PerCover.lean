import PerBase

/-!
# A bounded cover of a periodic cube by embedded windows

A grid with spacing `r + 1` covers each coordinate using only offsets
from zero to `r`. The number of windows is independent of the period,
and no window needs a divisibility assumption on that period.
-/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter

/-- Each patch can be surrounded by a box of radius `b * r` that fits
in a period, with space for one further layer of nearest neighbors. -/
theorem exists_cover (b : ℕ) (hb : 2 ≤ b) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 0 < r ∧ 2 * (b * r + 1) < n ∧
      ∃ A : Finset (T n), A.card ≤ C ∧
        ∀ y : T n, ∃ x ∈ A, ∃ z : Site, z ∈ box r ∧ embed n x z = y := by
  refine ⟨(4 * b)^3, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * b)] with n hn
  have : NeZero n := ⟨by omega⟩
  have hb' : 0 < 4 * b := by omega
  let r := n / (4 * b)
  have hlow : 4 * b * r ≤ n := Nat.mul_div_le n (4 * b)
  have hhigh : n < 4 * b * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have heq : n % (4 * b) + 4 * b * r = n := Nat.mod_add_div _ _
    have := Nat.mod_lt n hb'
    omega
  let center (a : Fin 3 → Fin (4 * b)) : T n :=
    fun i => (((a i).val * (r + 1) : ℕ) : ZMod n)
  refine ⟨r, Nat.div_pos hn hb', ?_, Finset.univ.image center, ?_, ?_⟩
  · rw [Nat.mul_assoc] at hlow
    omega
  · exact Finset.card_image_le.trans (by simp)
  · intro y
    let index (i : Fin 3) : Fin (4 * b) :=
      ⟨(y i).val / (r + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr
        ((y i).val_lt.trans hhigh)⟩
    let off : Site := fun i => ((y i).val % (r + 1) : ℕ)
    refine ⟨center index, Finset.mem_image_of_mem _ (Finset.mem_univ _), off, ?_, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, off]
      intro i
      have : (y i).val % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
      omega
    · funext i
      simp only [embed, center, index, off, Int.cast_natCast, ← Nat.cast_add]
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]

end Ising3D.Per
