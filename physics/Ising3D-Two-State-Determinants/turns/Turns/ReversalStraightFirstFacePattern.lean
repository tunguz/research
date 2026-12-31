import Turns.ReversalStraightFirstFacePrincipal

/-! # The two straight first-pole faces for the actual Taylor expansion -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments Taylor

variable {K : Type*} [NormedField K] [CharZero K]

theorem inadmissible (d : Exp) (h : ¬Admissible d) (k : ℕ) (hk : 0 < k) :
    Taylor.principal K box d k = 0 := by
  unfold Admissible at h
  by_cases h0 : d 0 + d 1 + d 4 = 0
  · exact no_active_principal d h0 k hk
  exact qB_regular d (by omega) (by omega) (by omega) (by omega) (by omega) k hk

theorem first_linear (d : Exp) (h : ¬A₁ d) :
    Taylor.principal K box d 1 = spike EIndex 2 d - spike pIndex 1 d := by
  by_cases ha : Admissible d
  · unfold A₁ at h
    rw [deg_0] at h
    have hu := ha.1
    have hc : ¬ 2 ≤ d 0 + d 1 + d 2 + d 3 + d 4 + d 5 := fun e => h ⟨ha,e⟩
    exact first_at d (by omega) (by omega) (by omega)
  have hp : d ≠ pIndex := fun he => ha (by rw [he]; simp [Admissible,pIndex])
  have hE : d ≠ EIndex := fun he => ha (by rw [he]; simp [Admissible,EIndex])
  rw [inadmissible d ha 1 (by decide),spike,spike,ite_eq_right hp,ite_eq_right hE,sub_zero]

/-- Exactly the axis assertions remaining once arbitrary phase and parameter
orders have been filtered. -/
def SimpleAtOne (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ d : Exp, d 3 = 0 → ∀ r : ℕ, Pole.Poly (slot K d (1,r,0) 1 * (1-X))

def SimpleAtTwo (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ a b : ℕ, 0 < a → a+b=2 → Pole.Poly (slot K q2Index (a,0,b) 1 * (1-X))

theorem first_quadratic (hl : SimpleAtOne K) (hq : SimpleAtTwo K)
    (d : Exp) (h : ¬A₂ d) :
    Taylor.principal K box d 2 = -spike q2Index 2 d := by
  by_cases he : d = q2Index
  · rw [he,spike,ite_eq_left rfl,pair_principal hq]
  rw [spike,ite_eq_right he,neg_zero]
  by_cases ha : Admissible d
  · unfold A₂ at h
    rw [deg_0] at h
    have hu := ha.1
    have hde : d 4 = 2 → 0 < d 0 + d 1 + d 2 + d 3 + d 5 := by
      intro hq
      by_contra! h₀
      apply he
      funext i
      fin_cases i <;> simp [q2Index] <;> omega
    have hc : ¬ 2 ≤ d 0 + d 1 + d 2 + d 3 + d 4 := fun e => h ⟨ha,e,hde⟩
    have hs := single_principal (K := K) d (by omega) (by omega)
    apply hs.above (n:=1) _ (by decide)
    rw [pow_one,mul_assoc]
    have h6 : Pole.Poly (6 : K⟦X⟧) := by simpa using (num_poly (K:=K) 6)
    exact h6.mul (hl d (by omega) _)
  exact inadmissible d ha 2 (by decide)

theorem pattern_of (hl : SimpleAtOne K) (hq : SimpleAtTwo K) :
    First.Pattern (Taylor.principal K box) := ⟨first_linear,first_quadratic hl hq⟩

end Turns.Reversal.Straight.First.Face

