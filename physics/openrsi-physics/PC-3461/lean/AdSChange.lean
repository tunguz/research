import AdSNormal

/- Naturality of the fully covariant curvature formula under a metric
   coordinate change. The map and its first three jets are evaluated at
   one point. The first and second metric identities are the chain rules. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSChange
open AdSGeometry LensBoost AdSNormal

set_option maxHeartbeats 1500000 in
theorem natural {a b : Chart} {x y : E} {R S : Tensor4 E} {Γ Δ : E → E → E}
    {L : E →L[ℝ] E} {H : E → E → E} {T : E → E → E → E}
    (fa : Formula a x R Γ) (fb : Formula b y S Δ)
    (sym : ∀ u v, b.g y u v = b.g y v u)
    (nondeg : ∀ u, (∀ v, b.g y u v = 0) → u = 0) (surj : Function.Surjective L)
    (met : ∀ i j, a.g x i j = b.g y (L i) (L j))
    (hs : ∀ i j, H i j = H j i)
    (ts : ∀ i j k, T i j k = T j i k) (ts' : ∀ i j k, T i j k = T i k j)
    (symd : ∀ p i j, dg b y p i j = dg b y p j i)
    (first : ∀ p i j, dg a x p i j =
      dg b y (L p) (L i) (L j) + b.g y (H p i) (L j) + b.g y (L i) (H p j))
    (second : ∀ u p i j, ddg a x u p i j =
      ddg b y (L u) (L p) (L i) (L j) + dg b y (H u p) (L i) (L j) +
      dg b y (L p) (H u i) (L j) + dg b y (L p) (L i) (H u j) +
      dg b y (L u) (H p i) (L j) + b.g y (T u p i) (L j) + b.g y (H p i) (H u j) +
      dg b y (L u) (L i) (H p j) + b.g y (H u i) (H p j) + b.g y (L i) (T u p j)) :
    ∀ i j k m, R i j k m = S (L i) (L j) (L k) (L m) := by
  -- The connection acquires the Hessian of the coordinate change.
  have connection (i j : E) : L (Γ i j) = Δ (L i) (L j) + H i j := by
    apply sub_eq_zero.mp
    apply nondeg
    intro v
    obtain ⟨k,rfl⟩ := surj v
    have ha := fa.koszul i j k
    have hb := fb.koszul (L i) (L j) (L k)
    rw [met, first, first, first] at ha
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    simp only [hs, sym] at ha hb ⊢
    linear_combination ha / 2 - hb / 2
  -- In the curvature combination the symmetric third derivatives cancel.
  -- The remaining mixed terms are four first-kind Koszul identities.
  intro i j k m
  have e₁ := fb.koszul (L i) (L m) (H j k)
  have e₂ := fb.koszul (L j) (L k) (H i m)
  have e₃ := fb.koszul (L i) (L k) (H j m)
  have e₄ := fb.koszul (L j) (L m) (H i k)
  rw [fa.curvature, fb.curvature]
  simp only [second, met, connection, map_add, LinearMap.add_apply]
  simp only [hs, ts, ts', sym, symd] at e₁ e₂ e₃ e₄ ⊢
  linear_combination (e₁ + e₂ - e₃ - e₄) / 2

#print axioms natural
end PC3461.AdSChange
end
