import Turns.ReversalStraightGrowthPhaseMonomial

/-! # Equality between the signed phase evaluation and the finite coefficient sum -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary Boundary.Active ProjectionMoments
variable {K A : Type*} [CommRing K] [CommRing A]

theorem phase_shifted (r b : A) (m n k : ℕ) (hm : m ≤ 3) (u : Index) :
    active (w A) (z A) (origin n
      (phaseC A (liftC A b * phaseSign A m u) * (X^k * waveMon r m u))) m =
    if n = k + ∑ j, passive m u j ∧ (∀ j, Even (passive m u j)) then
      b * r^(∑ j, passive m u j) *
        (∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : A)) *
        (∏ j : Fin 3, if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1)
    else 0 := by
  rw [origin_phaseC,origin_delay]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk,waveMon_ct _ _ _ hm]
    have he : n-k = ∑ j, passive m u j ↔ n = k + ∑ j, passive m u j := by omega
    simp only [he]
    split
    · rename_i h
      rw [he.mpr h.1]
      have factor : liftC A b * phaseSign A m u *
          ((liftC A r)^(∑ j, passive m u j) *
          ∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : Phases A)) =
          liftC A (b * r^(∑ j, passive m u j) *
            (∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : A))) * phaseSign A m u := by
        simp only [map_mul,map_pow,map_prod,map_natCast]
        ring
      rw [factor,active_sign]
    · rw [mul_zero,active_zero]
  · rw [ite_eq_right hk,mul_zero,active_zero,ite_eq_right (fun h => hk (by omega))]

theorem phase_monomial (φ : K →+* A) (p E c r : A) (m n : ℕ) (hm : m ≤ 3)
    (u : Index) (a : K) :
    active (w A) (z A)
      (origin (2*n) (phaseHom φ p E c r m (MvPolynomial.monomial u a))) m =
    if 2*n = 2*(u 0+u 1+u 2+u 5) + ∑ j, passive m u j ∧
        u 3=0 ∧ u 4=0 ∧ (∀ j, Even (passive m u j)) then
      φ a * (p^(u 0)*E^(u 1)*c^(u 2)*(r^2)^(u 5)) * r^(∑ j, passive m u j) *
        (∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : A)) *
        (∏ j : Fin 3, if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1)
    else 0 := by
  rw [phase_monomial_eval]
  by_cases h3 : u 3 = 0
  · by_cases h4 : u 4 = 0
    · simp only [h3,h4,pow_zero,one_mul,true_and,phase_shifted _ _ _ _ _ hm]
    · rw [zero_pow h4,mul_zero,zero_mul,map_zero,active_zero,ite_eq_right (fun h => h4 h.2.2.1)]
  · rw [zero_pow h3,zero_mul,zero_mul,map_zero,active_zero,ite_eq_right (fun h => h3 h.2.1)]

theorem phase_finite (φ : K →+* A) (p E c r : A) (m n : ℕ) (hm : m ≤ 3)
    (u : Index) (a : K) :
    (∑ d ∈ top n, φ (∑ t ∈ window d, if index u t = d ∧ activeCount m t = 0 then
      ((∏ j, phaseWeight m u t j : ℤ):K) * a else 0) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    active (w A) (z A) (origin (2*n) (phaseHom φ p E c r m (MvPolynomial.monomial u a))) m := by
  rw [finite,phase_monomial _ _ _ _ _ _ _ hm]

end Turns.Reversal.Straight.Infinity.Jet
