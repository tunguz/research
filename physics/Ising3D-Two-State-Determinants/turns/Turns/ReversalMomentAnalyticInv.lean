import Turns.ReversalMomentAnalytic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Order.Filter.Finite

/-!
# Geometric inversion in the inactive coefficient algebra

The inverse is constructed as a formal substitution. Each marker
coefficient requires only finitely many powers. Uniform convergence of
the coefficients to zero follows by treating a finite initial segment
of the powers using decay, and bounding the remaining powers uniformly
in all degrees and phase indices.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic
open PowerSeries Finset Filter

section Algebra
variable {R : Type*} [CommRing R]

def geometric (g : R⟦X⟧) : R⟦X⟧ := (mk 1 : R⟦X⟧).subst g

theorem geometric_mul {g : R⟦X⟧} (h₀ : constantCoeff g = 0) :
    geometric g * (1-g) = 1 := by
  have hs : HasSubst g := .of_constantCoeff_zero' h₀
  have h := congrArg (subst g) (mk_one_mul_one_sub_eq_one R)
  rw [subst_mul hs, subst_sub hs, subst_X hs, ← coe_substAlgHom hs,
    map_one, coe_substAlgHom hs] at h
  exact h

theorem coeff_geometric {g : R⟦X⟧} (h₀ : constantCoeff g = 0) (n : ℕ) :
    coeff n (geometric g) = ∑ r ∈ range (n+1), coeff n (g ^ r) := by
  rw [geometric, coeff_subst' (.of_constantCoeff_zero' h₀),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · simp
  intro r hr
  simp only [Finset.mem_coe, mem_range]
  by_contra! h
  obtain ⟨f,hf⟩ := X_dvd_iff.mpr h₀
  apply hr
  dsimp only
  rw [hf, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

end Algebra

variable {K : Type} [NormedField K] [IsUltrametricDist K] {μ : ℝ}
    {g : (Inact K)⟦X⟧}

theorem geometric_bounded (hμ : μ ≤ 1) (hb : Bounded g μ)
    (h₀ : constantCoeff g = 0) : Bounded (geometric g) 1 := by
  intro n i
  rw [coeff_geometric h₀, Analytic.coeff_sum]
  exact Analytic.sum_le zero_le_one fun r _ => (hb.pow r n i).trans (pow_le_one₀ hb.nonneg hμ)

theorem geometric_decays (hg : Decays g) (hμ : μ < 1) (hb : Bounded g μ)
    (h₀ : constantCoeff g = 0) : Decays (geometric g) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε hμ
  have h : ∀ᶠ n in atTop, ∀ r ∈ range N, ∀ i,
      ‖(coeff n (g^r)).coeff i‖ < ε :=
    (eventually_all_finset (range N)).mpr fun r _ => hg.pow r ε hε
  filter_upwards [h] with n hn i
  rw [coeff_geometric h₀, Analytic.coeff_sum]
  apply Analytic.sum_lt hε
  intro r _
  rcases lt_or_ge r N with hr|hr
  · exact hn r (mem_range.mpr hr) i
  · exact (hb.pow r n i).trans_lt ((pow_le_pow_of_le_one hb.nonneg hμ.le hr).trans_lt hN)

theorem inverse (hg : Decays g) (hμ : μ < 1) (hb : Bounded g μ)
    (h₀ : constantCoeff g = 0) :
    ∃ f : (Inact K)⟦X⟧, f * (1-g) = 1 ∧ Decays f ∧ Bounded f 1 :=
  ⟨geometric g, geometric_mul h₀, geometric_decays hg hμ hb h₀, geometric_bounded hμ.le hb h₀⟩


/-- A unit with constant term one whose nonconstant part has a uniform
strict bound has an inverse satisfying the same strict bound. -/
theorem inverse_close {f : (Inact K)⟦X⟧} (hf : Decays f) (h₀ : constantCoeff f = 1)
    (hb : Bounded (f-1) μ) (hμ : μ < 1) :
    ∃ u : D K, (u : (Inact K)⟦X⟧) * f = 1 ∧
      Bounded (u : (Inact K)⟦X⟧) 1 ∧ Bounded ((u : (Inact K)⟦X⟧) - 1) μ := by
  have hn : Bounded (1-f) μ := by rw [← neg_sub]; exact hb.neg
  obtain ⟨u,hu,hd,hb'⟩ := inverse (decays_one.sub hf) hμ hn (by simp [h₀])
  rw [sub_sub_cancel] at hu
  refine ⟨⟨u, hd⟩, hu, hb', ?_⟩
  simpa only [mul_sub,mul_one,hu,one_mul] using hb'.mul hn

end Turns.ReversalMoment.Analytic
