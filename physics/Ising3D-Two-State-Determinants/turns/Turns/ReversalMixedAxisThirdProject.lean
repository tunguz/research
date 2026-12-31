import Turns.ReversalMixedAxisThirdExtract

/-!
# Three active projections of the cubic term

The cost estimate excludes all other triples of strictly negative exponents.
The value at the surviving triple includes the three signs from Ξ.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries
open Reversal.ProjectionMoments
open AddMonoidAlgebra (single)

variable {R : Type*} [CommRing R]

theorem active_three {F : Phases R} (hF : Bounded F 3) :
    active (constantCoeff ∘ omegaSeries R) (constantCoeff ∘ xi R) F 3 =
    -F.coeff target := by
  have hx (j : ℤ) : constantCoeff (xi R j) = if j < 0 then -1 else 0 := by
    rw [xi_eq]
    split
    · rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, omega_coeff]
      simp
    · simp
  simp only [active, show 1 ≤ (3:ℕ) by decide, show 2 ≤ (3:ℕ) by decide, le_refl,
    ite_true, project, Finsupp.sum, Function.comp_apply, hx]
  rw [Finset.sum_eq_single target]
  · simp [target]
  · rintro ⟨i,j,k⟩ he hne
    have h := hF _ he
    simp only [cost] at h
    simp only [target,ne_eq,Prod.mk.injEq] at hne
    dsimp
    split_ifs <;> first | omega | simp
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem e1_cost (a : R) : Bounded (e₁ a) 1 := by
  unfold e₁
  apply Bounded.add
  · apply Bounded.add <;> exact bounded_single _ _ (by decide)
  · exact bounded_single _ _ (by decide)

theorem e2_cost (a : R) : Bounded (e₂ a) 2 := by
  unfold e₂
  apply Bounded.add
  · apply Bounded.add <;> exact bounded_single _ _ (by decide)
  · exact bounded_single _ _ (by decide)

theorem e3_cost (a : R) : Bounded (e₃ a) 3 :=
  bounded_single _ _ (by decide)

private theorem small_mul {x : Phases R} (hx : Bounded x 3) (a : R) :
    Bounded (AddMonoidAlgebra.singleZeroRingHom a*x) 3 :=
  (bounded_single 0 a (by decide : cost 0 ≤ 0)).mul hx

theorem log_cost [Algebra ℚ R] {p : (Phases R)⟦X⟧} (hp : constantCoeff p = 1)
    (h₁ : Bounded (coeff 1 p) 1) (h₂ : Bounded (coeff 2 p) 2)
    (h₃ : Bounded (coeff 3 p) 3) : Bounded (coeff 3 (logOf p)) 3 := by
  obtain ⟨v,hv⟩ := (show IsUnit (3:R) by
    simpa only [map_ofNat] using (algebraMap ℚ R).isUnit_map
      (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℚ) ≠ 0))).exists_left_inv
  let ι : R →+* Phases R := AddMonoidAlgebra.singleZeroRingHom
  have h : Bounded (ι v * (ι 3*coeff 3 p + ι (-3)*(coeff 1 p*coeff 2 p) + coeff 1 p^3)) 3 :=
    small_mul (((small_mul h₃ 3).add (small_mul (h₁.mul h₂) (-3))).add (h₁.pow 3)) v
  have he : ι v * 3 = 1 := by rw [← map_ofNat ι 3, ← map_mul, hv,map_one]
  rw [map_neg,map_ofNat,neg_mul,← sub_eq_add_neg,← coeff_log_three p hp,← mul_assoc,he,one_mul] at h
  exact h

theorem from_active [Algebra ℚ R] (M B t : R) {v : R⟦X⟧} (hv : v*r M B = 1)
    {p : (Phases R⟦X⟧)⟦X⟧} (hp : constantCoeff p = 1)
    (h₁ : coeff 1 p = e₁ (v*A M B t)) (h₂ : coeff 2 p = e₂ (v*D M B t))
    (h₃ : coeff 3 p = e₃ (v*N t)) :
    Formula M B t (active (constantCoeff ∘ omegaSeries R⟦X⟧) (constantCoeff ∘ xi R⟦X⟧)
      (coeff 3 (logOf p)) 3) := by
  have hb := log_cost hp (h₁.symm ▸ e1_cost _) (h₂.symm ▸ e2_cost _) (h₃.symm ▸ e3_cost _)
  rw [active_three hb]
  exact from_log M B t hv hp h₁ h₂ h₃

end Turns.ReversalMixed.Third
