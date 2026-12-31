import Turns.ReversalMixedAxisThirdMask

/-! # The exact two-variable series on each saturated face -/
noncomputable section
namespace Turns.ReversalMixed.Third.Mask
open PowerSeries Turns.Reversal.ProjectionMoments Input Turns.RepeatDegree Turns.Projection.Jet

variable {R k : Type*} [CommRing R] [CommRing k] (m : Mask) (φ : R →+* k)
  (D : Input R)

theorem push_L (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (i : Fin 3) :
    m.push φ (D.L i) =
      1 - C (C (φ D.M))*X*(1-C (C (m.point k i))) := by
  have hg := zeroTerm_bound (show Bounded (const (D.ρ * D.M^2) - const D.M * D.w i) 0 by
    rw [sub_eq_add_neg]
    exact (cc _).add ((cc _).mul (D.w_bound i)).neg)
  rw [L,map_add,push_one,m.push_mul φ good_X hg,push_X,push_zeroTerm,map_sub,
      pC,m.p₀ φ (cc _) (D.w_bound i),pC,pw _ _ _ ha]
  simp only [map_mul,map_sub,map_one,hr,map_zero]
  ring

theorem push_H (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (i : Fin 3) :
    m.push φ (D.H i) =
      1 - C (C (φ D.M))*X*(1-C (C (m.point k i))) +
      C (C (φ D.p))*X*((1+C (C (m.point k i)))^2*(C (C (m.slope k i))*C X)-2*0) := by
  have hg := firstTerm_bound
    (show Bounded (const (D.p + 2 * D.ρ * D.E) * D.S i - const (2 * D.p)) 1 by
      rw [sub_eq_add_neg]
      exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg)
  rw [H,map_add,push_L _ _ _ ha hr,m.push_mul φ good_X hg,push_X,push_firstTerm,map_sub,
    m.p₁ φ (cc _) (D.S_bound i),pC,pC₁,pS _ _ _ ha]
  simp only [map_mul,map_add,map_one,map_pow,map_sub,hr,map_zero]
  ring

theorem push_F (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) (i : Fin 3) :
    m.push φ (D.F i) =
      1 - (C (C (φ D.M))-C (C (φ D.B)))*X*(1-C (C (m.point k i))) +
      (C (C (φ D.p))+C (C (φ D.q)))*X*((1+C (C (m.point k i)))^2*
        (C (C (m.slope k i))*C X)-2*0) := by
  have hd := zeroTerm_bound (((cc D.B).mul (D.w_bound i)).add (cc D.ℓ))
  have hg := firstTerm_bound
    (show Bounded (const (D.p + D.q + D.ρ * D.E) * D.S i - const (2 * D.p + 2 * D.q)) 1 by
      rw [sub_eq_add_neg]
      exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg)
  rw [F,map_add,map_add,push_L _ _ _ ha hr,m.push_mul φ good_X hd,m.push_mul φ good_X hg,
    push_X,push_zeroTerm,push_firstTerm,map_sub,m.p₁ φ (cc _) (D.S_bound i),
    pC,pC₁,pS _ _ _ ha,map_add (m.project φ 0),m.p₀ φ (cc _) (D.w_bound i),
    pC,pC,pw _ _ _ ha]
  simp only [map_mul,map_add,map_one,map_pow,map_sub,hr,hl,map_zero]
  ring

theorem push_delta (ha : φ D.a₀ = 0) (i j l : Fin 3) :
    m.push φ (D.delta i j l) =
      (m.push φ (D.H i) - m.push φ (D.F i)) * m.push φ (D.F j) * m.push φ (D.F l) -
      C (C (φ D.E))*X^2 * (C (C (m.point k i))*(C (C (m.slope k j))*C X) +
        C (C (m.point k j))*(C (C (m.slope k i))*C X) - 2*0)*m.push φ (D.F l) := by
  have hq := (D.H_good i).sub (D.F_good i)
  have hg := firstTerm_bound ((cc (D.E * (1-D.a₀)^2)).mul (D.pair_bound i j))
  rw [delta,map_sub,m.push_mul φ (hq.mul (D.F_good j)) (D.F_good l),
    m.push_mul φ hq (D.F_good j),map_sub,m.push_mul φ ((good_X.pow 2).mul hg) (D.F_good l),
    m.push_mul φ (good_X.pow 2) hg,m.push_pow φ good_X,push_X,push_firstTerm,
    m.p₁ φ (cc _) (D.pair_bound i j),pC,pair]
  simp only [map_mul,map_add,map_one,map_pow,map_sub,ha,map_zero]
  ring

theorem push_quotient (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) :
    m.push φ D.quotient = scaled (C (C (φ D.M))) (C (C (φ D.B)))
      (C (C (φ D.p))) (C (C (φ D.E))) (C (C (φ D.q))) X 0
      (fun i => C (C (m.point k i))) (fun i => C (C (m.slope k i))*C X) := by
  rw [quotient,map_add,map_add,map_add,m.push_mul φ ((D.F_good 0).mul (D.F_good 1)) (D.F_good 2),
    m.push_mul φ (D.F_good 0) (D.F_good 1)]
  simp only [push_delta m φ D ha,push_F m φ D ha hr hl,push_H m φ D ha hr,scaled]

theorem transpose_X : transpose k X = C X := by
  rw [← Pole.transpose_map_C, PowerSeries.map_X]

theorem transpose_CC (a : k) : transpose k (C (C a)) = C (C a) := by
  rw [transpose_C,PowerSeries.map_C]

theorem transpose_CX : transpose k (C X) = X := by
  rw [transpose_C,PowerSeries.map_X]

theorem transpose_scaled (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) :
    transpose k (m.push φ D.quotient) = scaled (C (C (φ D.M))) (C (C (φ D.B)))
      (C (C (φ D.p))) (C (C (φ D.E))) (C (C (φ D.q))) (C X) 0
      (m.point k⟦X⟧⟦X⟧) (fun i => m.slope k⟦X⟧⟦X⟧ i * X) := by
  have hp (i : Fin 3) : C (C (m.point k i)) = m.point k⟦X⟧⟦X⟧ i := by
    simp [point]
  have hs (i : Fin 3) : C (C (m.slope k i)) = m.slope k⟦X⟧⟦X⟧ i := by
    fin_cases i <;> simp [slope,apply_ite (C (R := k)), apply_ite (C (R := k⟦X⟧))]
  rw [push_quotient m φ D ha hr hl]
  simp only [scaled,map_mul,map_sub,map_add,map_pow,map_zero,map_one,map_ofNat,transpose_CC,
    transpose_CX,transpose_X]
  simp only [hp,hs]

end Turns.ReversalMixed.Third.Mask
