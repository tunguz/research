import Turns.CycleExceptNorm
import Turns.CyclicDescent

/-! # Straight reductions at unit scale

A power of the pressure unit has nonconstant reduction. A walk confined to
one ray has reduced norm one. There is no ramification bound in this proof.
-/
noncomputable section
namespace Turns.StraightUnit
open Walk PowerSeries CycleExcept
variable {O K : Type*} [CommRing O] [Field K]

def straight (f : Ray → Mat O) : Blocks O := fun u v => if u = v then f u else 0

private theorem support (f : Ray → Mat O) (n : ℕ) (i j : State) (d : Site)
    (h : d ≠ n • step i.1) : walks (straight f) n i j d = 0 := by
  induction n generalizing i d with
  | zero => simp [walks, show d ≠ 0 by simpa using h]
  | succ n ih =>
    rw [walks]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : i.1 = k.1
    · apply mul_eq_zero_of_right
      apply ih
      rw [← he]
      intro hh
      apply h
      rw [succ_nsmul, ← hh]
      abel
    simp [straight, he]

theorem moment_zero (f : Ray → Mat O) {n : ℕ} (hn : 0 < n) :
    moment (straight f) n = 0 := by
  rw [moment_walks]
  refine Finset.sum_eq_zero fun i _ => support f n i i 0 ?_
  intro h
  have e := congrFun h i.1.1
  cases hi : i.1.2 <;> simp [step, Pi.smul_apply, hi, hn.ne'] at e
  omega

private theorem norm_one_char_zero [IsDomain O] [CharZero O] (f : Ray → Mat O) :
    normSeries (straight f) = 1 := by
  refine Euler.eq_of_logDerivative (normSeries_derivative _) ?_ (normSeries_constant _) (map_one _)
  rw [derivative_one, mul_zero, mul_one]
  ext n
  cases n <;> simp [moment_zero]

theorem norm_one (f : Ray → Mat O) : normSeries (straight f) = 1 := by
  let J := Ray × Fin 2 × Fin 2
  let B : Ray → Mat (MvPolynomial J ℤ) := fun u => Matrix.of fun i j => MvPolynomial.X (u,i,j)
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom O) (fun z : J => f z.1 z.2.1 z.2.2)
  have hm : mapBlocks φ (straight B) = straight f := by
    funext u v
    ext i j
    by_cases h : u = v <;> simp [mapBlocks, straight, B, φ, h]
  rw [← hm, ← map_normSeries, norm_one_char_zero, map_one]

variable [IsDomain O] [CharZero O] [CharP K 3]

theorem norm_nonconstant (ρ : O →+* K) {s : O} (hs : ρ s ≠ 0)
    {V : PowerSeries O} (hm : Euler.PressureRows s V) {A : PowerSeries O}
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A) :
    PowerSeries.map ρ A ≠ 1 := by
  rintro he
  obtain ⟨a,b,ha,_,hp⟩ := hm
  have hpow : Euler.scaledUnit (ρ s) ^ a = 1 := by
    rcases Euler.powers_of_logDerivative (Euler.scaledUnit_derivative s) hv
      (Euler.scaledUnit_one s) hA hp with h | h
    · simpa only [map_pow, Euler.map_scaledUnit, he, one_pow] using! congrArg (PowerSeries.map ρ) h
    · simpa only [map_mul, map_pow, Euler.map_scaledUnit, he, one_pow, mul_one, map_one]
        using! congrArg (PowerSeries.map ρ) h
  have ho := Euler.order_pow_sub_one 3 (Euler.scaledUnit_one (ρ s)) ha
  have h6 : (Euler.scaledUnit (ρ s) - 1).order = 6 :=
    Euler.order_rescale_sub_one hs (Euler.pressureUnit_order K)
  rw [hpow, sub_self, order_zero, h6, nsmul_eq_mul] at ho
  norm_cast at ho

theorem no_match (ρ : O →+* K) {s : O} (hs : ρ s ≠ 0)
    {T : Blocks O} (hm : Euler.PressureRows s (mk fun n => if n = 0 then 0 else -moment T n))
    (h : ∀ u v, u ≠ v → (T u v).map ρ = 0) : False := by
  apply norm_nonconstant ρ hs hm (normSeries_constant T) (normSeries_derivative T)
  rw [map_normSeries]
  have ht : mapBlocks ρ T = straight (fun u => (T u u).map ρ) := by
    funext u v
    by_cases he : u = v
    · subst v; simp [mapBlocks, straight]
    · simp [mapBlocks, straight, he, h u v he]
  rw [ht, norm_one]

theorem cyclic (ρ : O →+* K) {s : O} {p : Fin 7 → O}
    (hm : Euler.PressureRows s (mk fun n => if n = 0 then 0 else -moment (CyclicDescent.model p) n))
    (h2 : ρ (p 2) = 0) (h3 : ρ (p 3) = 0) (h4 : ρ (p 4) = 0)
    (h5 : ρ (p 5) = 0) (h6 : ρ (p 6) = 0) : ρ s = 0 := by
  by_contra hs
  refine no_match ρ hs hm (fun u v huv => ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [CyclicDescent.model, rule, cyclicTurns, Matrix.map_apply, ite_eq_right huv] <;>
    split_ifs <;> simp [h2,h3,h4,h5,h6]

end Turns.StraightUnit
