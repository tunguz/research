import EvansCodazziLaw

/-! Conservation of the four mixed densities, then of the normal one.
Squaring the densities removes all radicals. The extra positive factor in
the normal density is bounded by four at both ends of the exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology Matrix
noncomputable section
namespace PC3461.Evans.Symbol

def densityWeight (i : Fin 5) (y : ℝ) : ℝ :=
  if i = 4 then (5*y+26)/(5*y+7) else 1

theorem weight_bounds (i : Fin 5) {y : ℝ} (hy : 0 < y) :
    0 < densityWeight i y ∧ densityWeight i y ≤ 4 := by
  unfold densityWeight
  split
  · exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · norm_num

theorem density_const (i : Fin 5) {y : ℝ} (hy : 0 < y)
    {S : Set ℝ} {f : ℝ → ℝ}
    (hd : HasDerivWithinAt f (-(attenuation i y * f y)/y) S y) :
    HasDerivWithinAt (fun t => densityWeight i t * (t*(5*t+26)*f t)^2) 0 S y := by
  have h := hasDerivAt_id' y
  have ha := (h.const_mul 5).add_const 26
  have hx := (h.const_mul 5).add_const 7
  have hp := (((h.mul ha).hasDerivWithinAt).mul hd).pow 2
  by_cases hi : i = 4
  · simp only [densityWeight,hi,ite_true]
    refine (((ha.div hx (by positivity)).hasDerivWithinAt).mul hp).congr_deriv ?_
    simp only [attenuation,hi,ite_true,Pi.mul_apply,Pi.pow_apply,Pi.div_apply]
    field_simp
    ring
  · simp only [densityWeight,hi,ite_false,one_mul]
    refine hp.congr_deriv ?_
    simp only [attenuation,hi,ite_false,Pi.mul_apply]
    field_simp
    ring

variable {S : Set ℝ} {F : Filter ℝ} [F.NeBot]

theorem vanish_of_decay (i : Fin 5) (hc : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    (hpos : ∀ y ∈ S, 0 < y) (he : ∀ᶠ y in F, y ∈ S)
    {f : ℝ → ℝ} (hd : ∀ y ∈ S, HasDerivWithinAt f (-(attenuation i y * f y)/y) S y)
    (hl : Tendsto (fun y => y*(5*y+26)*f y) F (𝓝 0)) :
    ∀ y ∈ S, f y = 0 := by
  let B := fun y => densityWeight i y * (y*(5*y+26)*f y)^2
  have hb (y) (hy : y ∈ S) : HasDerivWithinAt B 0 S y := density_const i (hpos y hy) (hd y hy)
  have hc' (x y) (hx : x ∈ S) (hy : y ∈ S) : B x = B y := by
    refine hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := B)
      (fun t ht => (hb t ht).differentiableWithinAt) (fun t ht => ?_) hx hy
    rw [← toSpanSingleton_derivWithin,(hb t ht).derivWithin (hu t ht)]
    simp
  have lim : Tendsto B F (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (g := fun y => 4*(y*(5*y+26)*f y)^2) ?_
    · exact he.mono fun y hy => mul_nonneg (weight_bounds i (hpos y hy)).1.le (sq_nonneg _)
    · exact he.mono fun y hy =>
        mul_le_mul_of_nonneg_right (weight_bounds i (hpos y hy)).2 (sq_nonneg _)
    · simpa using (hl.pow 2).const_mul 4
  intro y hy
  have hz : B y = 0 := tendsto_nhds_unique tendsto_const_nhds (lim.congr'
    (he.mono fun t ht => hc' t y ht hy))
  have hp := hpos y hy
  have hw := (weight_bounds i hp).1
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hw.ne'))).resolve_left
    (by positivity)

theorem propagate_constraints {u : ℝ} (h : 0 < u)
    (hc : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    (hpos : ∀ y ∈ S, 0 < y) (he : ∀ᶠ y in F, y ∈ S)
    (V : ℝ → Jet)
    (hd : ∀ y ∈ S, ∀ i, HasDerivWithinAt (fun t => V t i)
      ((∑ j, coeff y u i j * V y j) / y) S y)
    (hl : ∀ i, Tendsto (fun y => y*(5*y+26) * ((constraintMatrix y u) *ᵥ V y) i) F (𝓝 0)) :
    ∀ y ∈ S, (constraintMatrix y u) *ᵥ V y = 0 := by
  have tangential (j : Fin 5) (hj : j ≠ 4) :
      ∀ y ∈ S, (constraintMatrix y u *ᵥ V y) j = 0 := by
    refine vanish_of_decay j hc hu hpos he
      (f := fun t => (constraintMatrix t u *ᵥ V t) j) (fun y hy => ?_) (hl j)
    exact constraint_law (hpos y hy) h j (hd y hy) (fun heq => False.elim (hj heq))
  intro y hy
  funext i
  exact vanish_of_decay i hc hu hpos he (f := fun t => (constraintMatrix t u *ᵥ V t) i)
    (fun t ht => constraint_law (hpos t ht) h i (hd t ht)
      (fun _ j hj => tangential j hj t ht)) (hl i) y hy

#print axioms density_const
#print axioms vanish_of_decay
#print axioms propagate_constraints
end PC3461.Evans.Symbol
