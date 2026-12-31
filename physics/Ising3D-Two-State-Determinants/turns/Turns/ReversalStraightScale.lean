import Turns.ReversalStraightFirst
import Mathlib.Data.Fin.VecNotation

/-!
The change from the first straight pole to the second. The square root of the
radius is taken in ℝ, never in the valued field. In particular this step does
not require a restriction on ramification, or a nonzero extremal parameter
chosen in advance.
-/
namespace Turns.Reversal.Straight.First

open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x : Point K}

def Strict (x : Point K) : Prop :=
  ‖x 0‖ < ‖x 5‖ ∧ ‖x 1‖ < ‖x 5‖ ∧ ‖x 2‖ < ‖x 5‖

/-- (p, E, ℓ', B, q, ρ) ↦ (D, e, V, B, q, ρ). -/
def nextScale (x : Point K) : Point K :=
  ![2*x 0/x 5+8*x 1, x 1/x 5, x 2/x 5+2*x 3-4*x 1, x 3, x 4, x 5]

omit [IsUltrametricDist K] in
private theorem times_le {u v : K} (hu : ‖u‖ ≤ 1) : ‖u*v‖ ≤ ‖v‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem Strict.next_small (hs : Strict x) (hx : Small x) : Small (nextScale x) := by
  have hr : 0 < ‖x 5‖ := (norm_nonneg _).trans_lt hs.1
  have div_lt {z : K} (hz : ‖z‖ < ‖x 5‖) : ‖z/x 5‖ < 1 := by
    rwa [norm_div, div_lt_one hr]
  have h₂ : ‖(2 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have h₄ : ‖(4 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 4
  have h₈ : ‖(8 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 8
  intro i
  fin_cases i
  · exact add_lt (div_lt ((times_le h₂).trans_lt hs.1)) ((times_le h₈).trans_lt (hx 1))
  · exact div_lt hs.2.1
  · exact sub_lt (add_lt (div_lt hs.2.2) ((times_le h₂).trans_lt (hx 3)))
      ((times_le h₄).trans_lt (hx 1))
  · exact hx 3
  · exact hx 4
  · exact hx 5

theorem Strict.recover (hs : Strict x) (hx : Small x) (h₃ : ‖(3 : K)‖ < 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : radius (nextScale x) ≤ t^2) :
    fast x ≤ t := by
  have hr : 0 < ‖x 5‖ := (norm_nonneg _).trans_lt hs.1
  have div_le {z : K} (hz : ‖z/x 5‖ ≤ t) : ‖z‖ ≤ t := by
    rw [norm_div, div_le_iff₀ hr] at hz
    exact hz.trans (mul_le_of_le_one_right ht (hx 5).le)
  have hts : t^2 ≤ t := by simpa [sq] using mul_le_of_le_one_right ht ht'
  obtain ⟨hde,hvb⟩ := max_le_iff.mp hb
  obtain ⟨hd,he⟩ := max_le_iff.mp (hde.trans hts)
  obtain ⟨hv,hb⟩ := max_le_iff.mp hvb
  have hB : ‖x 3‖ ≤ t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht hb
  have hE : ‖x 1‖ ≤ t := div_le he
  have h₄ : ‖(4 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 4
  have h₈ : ‖(8 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 8
  have hp : ‖2*x 0‖ ≤ t := by
    apply div_le
    rw [show 2*x 0/x 5 = nextScale x 0 - 8*x 1 by
      change _ = (2*x 0/x 5+8*x 1)-8*x 1
      ring]
    exact (norm_sub_max _ _).trans (max_le hd ((times_le h₈).trans hE))
  rw [norm_mul, Leading.norm_two h₃, one_mul] at hp
  refine max_le (max_le hp hE) (max_le (div_le ?_) hB)
  rw [show x 2/x 5 = nextScale x 2 + 4*x 1 - 2*x 3 by
    change _ = x 2/x 5+2*x 3-4*x 1 + 4*x 1 - 2*x 3
    ring]
  exact (norm_sub_max _ _).trans (max_le
    ((norm_add_le_max _ _).trans (max_le (hv.trans hts) ((times_le h₄).trans hE)))
    ((times_le (Leading.norm_two h₃).le).trans hB))

/-- A surviving straight configuration with the indicated pole expansions
would have to belong to the previously isolated zero case. -/
theorem zero_case [CharZero K] {P : Exp → ℕ → K}
    (h₃ : ‖(3 : K)‖ < 1) (hx : Small x) (hs : Strict x) (he : Estimates x)
    (h : Projection (nextScale x) P) (g : FourSlices (nextScale x) P) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 4 = 0 := by
  have hu := hs.next_small hx
  let t := Real.sqrt (radius (nextScale x))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hn : 0 ≤ radius (nextScale x) :=
    (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have htx : radius (nextScale x) = t^2 := (Real.sq_sqrt hn).symm
  have ht' : t < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [← htx, one_pow]
    exact max_lt (max_lt (hu 0) (hu 1)) (max_lt (hu 2)
      ((pow_lt_one₀ (norm_nonneg _) (hu 3) (by decide : 2 ≠ 0))))
  have hf := hs.recover hx h₃ ht ht'.le htx.le
  have hq : ‖x 4‖ ≤ t := (he.fast_bound h₃ hx).trans hf
  rcases ht.eq_or_lt with ht0 | ht0
  · rw [← ht0] at hf hq
    obtain ⟨hp,hE⟩ := max_le_iff.mp (max_le_iff.mp hf).1
    exact ⟨norm_le_zero_iff.mp hp,norm_le_zero_iff.mp hE,norm_le_zero_iff.mp hq⟩
  · exact (no_saturated h g h₃ hu ht0 ht' htx hq).elim

end Turns.Reversal.Straight.First
