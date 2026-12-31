import Turns.ReversalStraightGrowthPhase
import Turns.ReversalStraightGrowthFinite

/-! # Upper-face inactive waves and scalar shifts -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary ProjectionMoments
variable {A : Type*} [CommRing A]

private theorem all_three {p : Fin 3 → Prop} :
    (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨h0,h1,h2⟩ j
    fin_cases j <;> assumption

def waveMon (r : A) (m : ℕ) (u : Index) : Series (Phases A) :=
  ∏ j, waveVar r m j ^ u (wi j)

theorem waveMon_ct (r : A) (m n : ℕ) (hm : m ≤ 3) (u : Index) :
    origin n (waveMon r m u) =
      if n = ∑ j, passive m u j ∧ (∀ j, Even (passive m u j)) then
        (liftC A r)^n * ∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : Phases A)
      else 0 := by
  rcases show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega with rfl|rfl|rfl|rfl
  · have h (j : Fin 3) : waveVar r 0 j = wave (liftC A r) j := by
      simp [waveVar]
    simp only [waveMon,h,passive,not_lt_zero,↓reduceIte]
    exact waves_ct _ _ _
  · have h : waveMon r 1 u =
        wave (liftC A r) 0 ^ u (wi 1) * wave (liftC A r) 1 ^ u (wi 2) := by
      rw [waveMon,Fin.prod_univ_three]
      change 1 ^ u (wi 0) * (wave (liftC A r) 0 ^ u (wi 1)) * _ = _
      rw [one_pow,one_mul]
      rfl
    rw [h,wave_pair_ct]
    simp [Fin.prod_univ_three,Fin.sum_univ_three,all_three,passive]
  · have h : waveMon r 2 u = wave (liftC A r) 0 ^ u (wi 2) := by
      rw [waveMon,Fin.prod_univ_three]
      change 1 ^ u (wi 0) * 1 ^ u (wi 1) * _ = _
      rw [one_pow,one_pow,one_mul,one_mul]
      rfl
    rw [h,wave_ct]
    simp [Fin.prod_univ_three,Fin.sum_univ_three,all_three,passive]
  · have h : waveMon r 3 u = 1 := by
      simp [waveMon,waveVar]
    rw [h]
    cases n <;> simp [passive,origin_def]

theorem origin_phaseC (a : Phases A) (n : ℕ) (f : Series (Phases A)) :
    origin n (phaseC A a * f) = a * origin n f := by
  rw [phaseC,RingHom.comp_apply,constantPhase,map_C,origin_def,coeff_C_mul,origin_def]
  exact AddMonoidAlgebra.coeff_single_zero_mul (coeff n f) a 0

theorem origin_delay (k n : ℕ) (f : Series A) :
    origin n (X^k * f) = if k ≤ n then origin (n-k) f else 0 := by
  rw [origin_def,coeff_X_pow_mul',origin_def]
  split <;> simp

theorem shift_phaseC (a : A) : shift (liftC A a) = phaseC A (liftC A a) * X ^ 2 := by
  simp [shift,phaseC,constantPhase]

end Turns.Reversal.Straight.Infinity.Jet
