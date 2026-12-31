import Turns.ReversalMixedAuxSolutionU
import Turns.ReversalDecaySector

/-!
# Testing a formal substitution at the fixed pole

A row at the fixed pole has denominator a power of 1−X independent of
all parameters. Expand its polynomial numerator into monomials. Applying
the test at infinity to the resulting finite sum commutes with extracting
any fixed coefficient of the perturbation parameter.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Reversal.Poles PowerSeries Projection.Mixed Decay Decay.PoleGroup

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 700000 in
theorem axisSub_eq (x z : R) (Y : R⟦X⟧) (p : Tri R) :
    axisSub x z Y p = (axisP x z p).eval₂ C Y := by
  have h : axisSub x z Y = (Polynomial.eval₂RingHom C Y).comp (axisP x z) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext
        · intro a
          simp [axisSub,axisP,subst]
        · simp [axisSub,axisP,subst]
      · simp [axisSub,axisP,subst]
    · simp [axisSub,axisP,subst]
  rw [h]
  rfl

variable [Nontrivial R] (G : PoleGroup R)

theorem test_axis_C {f : R⟦X⟧} (hf : f ∈ G.split.ambient) (c : R) :
    G.test (C c * f) = C c * G.test f := by
  obtain ⟨hl,hr⟩ := G.split.part_mem hf
  have hl' := (G.test_scale hl c).1
  have hr' := G.split.rmul (G.C_right c) hr
  have ht : G.test (G.split.part f) = G.test f := by
    apply G.test_unique (G.split.lmem hl)
    rw [Test,G.part_left hl]
    exact G.test_spec hf
  calc
    _ = G.test (C c * G.split.part f + C c * (f - G.split.part f)) := by
      rw [← mul_add, add_sub_cancel]
    _ = _ := by rw [G.test_add (G.split.lmem hl') (G.split.rmem hr'),
      G.test_right hr',add_zero,(G.test_scale hl c).2,ht]

theorem axis_C_mem {f : R⟦X⟧} (hf : f ∈ G.split.ambient) (c : R) :
    C c * f ∈ G.split.ambient :=
  G.split.ambient.mul_mem (G.split.rmem (G.C_right c)) hf

theorem test_axis_sum {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i, f i ∈ G.split.ambient) (c : ι → R) :
    G.test (∑ i ∈ s, C (c i)*f i) = ∑ i ∈ s, C (c i)*G.test (f i) := by
  rw [G.test_sum (fun i _ => axis_C_mem G (hf i) (c i))]
  exact Finset.sum_congr rfl fun i _ => test_axis_C G (hf i) _

def axisConst : R →+* Tri R := Polynomial.C.comp (Polynomial.C.comp Polynomial.C)

theorem axis_decomp (h₁ : factor 1 ∈ G.pole) {F : (Tri R)⟦X⟧}
    (h : Localized (factor 1) F) :
    ∃ (s : Finset ℕ) (a : ℕ → Tri R) (g : ℕ → R⟦X⟧),
      (∀ i, g i ∈ G.split.ambient) ∧
      F = ∑ i ∈ s, C (a i) * PowerSeries.map axisConst (g i) := by
  obtain ⟨d,p,hp⟩ := h
  let D := factor (1:R)^d
  have hd := G.pole.pow_mem h₁ d
  have hu : IsUnit (↑D : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe]
    exact G.base _ hd
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have he : F * PowerSeries.map axisConst (↑D : R⟦X⟧) = ↑p := by
    simp only [D,factor,map_one,one_mul,Polynomial.coe_pow,Polynomial.coe_sub,
      Polynomial.coe_one,Polynomial.coe_X,map_pow,map_sub,PowerSeries.map_X] at hp ⊢
    exact hp
  have hp' : (↑p : (Tri R)⟦X⟧) =
      ∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i) * X^i := by
    have hw := congrArg Polynomial.coeToPowerSeries.ringHom p.as_sum_range_C_mul_X_pow
    rw [map_sum] at hw
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
      using hw
  refine ⟨Finset.range (p.natDegree+1),p.coeff,fun i => X^i*v,?_,?_⟩
  · intro i
    apply G.ambient_iff.mpr
    exact ⟨D,hd,1,G.away.one_mem,Polynomial.X^i,by
      rw [mul_one,mul_assoc,mul_comm v,hv,mul_one,Polynomial.coe_pow,Polynomial.coe_X]⟩
  · calc
      F = (↑p : (Tri R)⟦X⟧) * PowerSeries.map axisConst v := by
        rw [← he,mul_assoc,← map_mul,hv,map_one,mul_one]
      _ = _ := by
        rw [hp',Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,map_pow,PowerSeries.map_X,mul_assoc]


omit [Nontrivial R] in
private theorem slice_term (j : ℕ) (a g : R⟦X⟧) :
    slice j (C a * PowerSeries.map C g) = C (coeff j a) * g := by
  rw [slice_mul]
  congr 1
  ext1 n
  rw [slice_coeff]
  cases n <;> simp

omit [Nontrivial R] in
private theorem slice_sum {ι : Type*} (s : Finset ι) (j : ℕ)
    (a g : ι → R⟦X⟧) :
    slice j (∑ i ∈ s, C (a i) * PowerSeries.map C (g i)) =
      ∑ i ∈ s, C (coeff j (a i)) * g i := by
  ext1 n
  simp only [slice_coeff,map_sum,← slice_term]

omit [Nontrivial R] in
private theorem axis_map_const {S : Type*} [CommRing S]
    (ψ : Tri R →+* S) (σ : R →+* S) (h : ∀ r, ψ (axisConst r) = σ r) (g : R⟦X⟧) :
    PowerSeries.map ψ (PowerSeries.map axisConst g) = PowerSeries.map σ g := by
  ext1 n
  simp only [coeff_map,h]

set_option maxHeartbeats 800000 in
theorem axis_test_poly (h₁ : factor 1 ∈ G.pole) {F : (Tri R)⟦X⟧}
    (h : Localized (factor 1) F) (x z : R) (k : ℕ) :
    ∃ p : Polynomial R,
      (∀ y, p.eval y = coeff k (G.test (PowerSeries.map (subst x y z) F))) ∧
      ∀ (Y : R⟦X⟧) j, let f := slice j (PowerSeries.map (axisSub x z Y) F)
        f ∈ G.split.ambient ∧ coeff j (p.eval₂ C Y) = coeff k (G.test f) := by
  obtain ⟨s,a,g,hg,he⟩ := axis_decomp G h₁ h
  refine ⟨∑ i ∈ s, axisP x z (a i) * Polynomial.C (coeff k (G.test (g i))),?_,?_⟩
  · intro y
    have hm (u : R⟦X⟧) :
        PowerSeries.map (subst x y z) (PowerSeries.map axisConst u) = u := by
      rw [axis_map_const _ (RingHom.id R) (fun r => subst_const x y z r)]
      simp
    rw [he,map_sum]
    simp only [map_mul,PowerSeries.map_C,hm]
    rw [test_axis_sum G s hg (fun i => subst x y z (a i)),map_sum]
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,coeff_C_mul]
    rfl
  · intro Y j
    have hm (u : R⟦X⟧) :
        PowerSeries.map (axisSub x z Y) (PowerSeries.map axisConst u) = PowerSeries.map C u := by
      apply axis_map_const
      intro a
      simp [axisSub,axisConst,subst]
    dsimp only
    rw [he,map_sum]
    simp only [map_mul,PowerSeries.map_C,hm]
    rw [slice_sum s j (fun i => axisSub x z Y (a i)) g]
    refine ⟨G.split.ambient.sum_mem (fun i _ => axis_C_mem G (hg i) _),?_⟩
    rw [test_axis_sum G s hg (fun i => coeff j (axisSub x z Y (a i)))]
    simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      map_sum,coeff_mul_C,coeff_C_mul,axisSub_eq]

end Turns.ReversalMixed.Implicit
