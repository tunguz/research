import Turns.ReversalSharedScale
import Turns.ReversalSharedUxRows

/-!
# Trace-polynomial interface for the ux = 1 chart

Only eight rooted traces are needed. The four-variable integral polynomial
identities specifying them are separated below from all target and norm data.
-/

noncomputable section
namespace Turns.Reversal.Shared.Ux

/-- Degree 2k+4 and its sparse polynomial. -/
def rows : List (ℕ × List Mon) :=
  [(0,P4), (1,P6), (2,P8), (3,P10), (4,P12), (5,P14), (6,P16), (7,P18)]

def Table (K : Type*) [NormedField K] : Prop :=
  ∀ E θ r i : K, θ ≠ 0 → ∀ k p, (k,p) ∈ rows →
    P θ 1 E r i k = eval (entry E θ r i) p

variable {K : Type*} [NormedField K] [CharZero K]
  {Q : ℚ} {E θ r i y : K}

theorem of_P (tables : Table K) (hQ : Q ≠ 0) (hy : 0 < ‖y‖)
    (hθ : 0 < ‖θ‖) (h : Fits (P θ 1 E r i) y Q) : Raw E θ r i y := by
  have ht := tables E θ r i (norm_pos_iff.mp hθ)
  have h0 := ht 0 P4 (by simp [rows])
  have h4 : eval (entry E θ r i) P4 ≠ 0 := by
    have hy' := norm_pos_iff.mp hy
    rw [← h0, h.four]
    exact mul_ne_zero (by exact_mod_cast hQ) (pow_ne_zero _ hy')
  have hz (k : ℕ) (p : List Mon) (hm : (k,p) ∈ rows) (hk : k ≤ 7) :
      eval (entry E θ r i) p =
        (Residue.pressure (2*k+4) : K) * y^k * eval (entry E θ r i) P4 := by
    rw [← ht k p hm, h.coeff k, h0, Pressure.z_table_le_twenty _ (by omega)]
    ring
  refine ⟨⟨h4, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [Residue.pressure] using hz 1 P6 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 2 P8 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 3 P10 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 5 P14 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 7 P18 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 4 P12 (by simp [rows]) (by decide)
  · simpa [Residue.pressure] using hz 6 P16 (by simp [rows]) (by decide)

end Turns.Reversal.Shared.Ux
