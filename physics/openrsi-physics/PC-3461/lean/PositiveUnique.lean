import PositiveTwist

/- Fixing G, D, P and the square of the conserved twist fixes the Gram
   matrix up to the constant change e₂ ↦ τ e₁ + σ e₂ with σ² = 1.
   The identity extends to both axes, even when P vanishes at one end. -/
open Set BiaxialHorizon
set_option autoImplicit false
noncomputable section

namespace PC3461.PositiveUnique

private theorem lower_entry {P Y Z U V σ τ : ℝ} (hP : 0 < P) (hs : σ^2 = 1)
    (hu : U = σ*Y+τ*P) (hd : P*V-U^2 = P*Z-Y^2) :
    V = Z+2*σ*τ*Y+τ^2*P := by
  apply mul_left_cancel₀ hP.ne'
  rw [hu] at hd
  linear_combination hd + Y^2 * hs

/-- Simultaneously recover the angular functions on the entire closed interval.
If both twists vanish the sign is free. The proof only divides by the angular
coefficient P on the interior. -/
theorem gram {a b k l : ℝ} {d e : OrbitData}
    (rd : RegularSphericalData a b d) (re : RegularSphericalData a b e)
    (hg : EqOn e.gamma d.gamma (Icc a b))
    (hp : EqOn e.g11 d.g11 (Icc a b))
    (hd : EqOn e.determinant d.determinant (Icc a b))
    (hk : ∀ x ∈ Ioo a b, PositiveTwist.twist d x = k)
    (hl : ∀ x ∈ Ioo a b, PositiveTwist.twist e x = l)
    (hsq : l^2 = k^2) :
    ∃ σ τ : ℝ, σ^2 = 1 ∧ l = σ*k ∧ ∀ x ∈ Icc a b,
      e.g12 x = σ*d.g12 x + τ*d.g11 x ∧
      e.g22 x = d.g22 x + 2*σ*τ*d.g12 x + τ^2*d.g11 x := by
  obtain ⟨σ, hs, hsign⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ l = σ*k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  let f := fun x => e.g12 x / e.g11 x - σ * (d.g12 x / d.g11 x)
  have hf (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt f 0 x := by
    refine ((PositiveTwist.omega_deriv re hx).fun_sub
      ((PositiveTwist.omega_deriv rd hx).const_mul σ)).congr_deriv ?_
    have hc := Ioo_subset_Icc_self hx
    rw [hl x hx, hk x hx, hg hc, hp hc, hsign]
    ring
  have diff : DifferentiableOn ℝ f (Ioo a b) :=
    fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  have zder : EqOn (deriv f) 0 (Ioo a b) := fun x hx => (hf x hx).deriv
  obtain ⟨z, hz⟩ := exists_between rd.interval_nonempty
  let τ := f z
  have extend : Icc a b ⊆ closure (Ioo a b) := by
    rw [closure_Ioo rd.interval_nonempty.ne]
  have h12 : EqOn e.g12 (fun y => σ*d.g12 y+τ*d.g11 y) (Ioo a b) := by
    intro x hx
    have hfx : f x = τ := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo diff zder hx hz
    have hp0 := (rd.angular_positive x hx).1.ne'
    unfold f at hfx
    rw [hp (Ioo_subset_Icc_self hx)] at hfx
    field_simp at hfx
    linarith
  have h22 : EqOn e.g22 (fun y => d.g22 y+2*σ*τ*d.g12 y+τ^2*d.g11 y) (Ioo a b) := by
    intro x hx
    apply lower_entry (rd.angular_positive x hx).1 hs (h12 hx)
    have heq := hd (Ioo_subset_Icc_self hx)
    unfold OrbitData.determinant at heq
    rw [hp (Ioo_subset_Icc_self hx)] at heq
    exact heq
  have h11c := rd.smooth_g11.continuousOn
  have h12c := rd.smooth_g12.continuousOn
  have h22c := rd.smooth_g22.continuousOn
  refine ⟨σ, τ, hs, hsign, fun _ hx => ⟨?_, ?_⟩⟩
  · exact h12.of_subset_closure re.smooth_g12.continuousOn
      ((continuousOn_const.mul h12c).add (continuousOn_const.mul h11c))
      Ioo_subset_Icc_self extend hx
  · exact h22.of_subset_closure re.smooth_g22.continuousOn
      ((h22c.add (continuousOn_const.mul h12c)).add (continuousOn_const.mul h11c))
      Ioo_subset_Icc_self extend hx

#print axioms gram
end PC3461.PositiveUnique
end
