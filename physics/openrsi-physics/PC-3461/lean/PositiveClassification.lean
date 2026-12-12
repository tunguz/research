import PositiveReconstruction
import PositiveSingle
import PositiveFlow

/- Positive Lambda classification at the level of the registered orbit
data. The passage to geometric isometries and the lattice of periods is
given in POSITIVE_ISOMETRIES.md. -/
open Set BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.Positive
open PositiveProfiles

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

variable {Λ s t : ℝ}

/-- Every point in the dimensionless parameter domain has a representative
satisfying the original two-axis and vacuum conditions. -/
theorem sufficient (hl : 0 < Λ) (h : Domain Λ s t) :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧
      VacuumEquations Λ (-1) 1 d ∧ Profile Λ 1 s t d := by
  obtain ⟨hs,hs1,ht,hns⟩ := h
  rcases ht.eq_or_lt with edge | strict
  · have sp : 0 < s := by
      by_contra! hz
      have h0 := le_antisymm hz hs
      rw [h0, mul_zero] at edge
      linarith
    have te : t = Λ*(s-1) := by linarith
    subst t
    let d := PositiveSingle.single Λ s
    have reg := PositiveSingle.regular hl sp hs1
    have hk : (0:ℝ)^2 = 8*(1-s^2)*(Λ*(s-1)+2*Λ)*((Λ*(s-1)+Λ)^2-Λ^2*s^2) := by ring
    have ho : ∀ x ∈ J, HasDerivAt (fun _ : ℝ => (0:ℝ))
        (0/((1+s*x)*(angular Λ (Λ*(s-1)) 1 s x)^2)) x := by
      intro x _
      rw [zero_div]
      exact hasDerivAt_const x _
    obtain ⟨_,_,_,fl⟩ := PositiveFlow.flow hl hs hs1 edge.le hns hk ho
    have vac : VacuumEquations Λ (-1) 1 d := by
      refine transfer (vacuum_of_flow fl) rfl rfl ?_ ?_
      · funext x
        simp [d, PositiveSingle.single, horizonData]
      · intro x hx
        change (PositiveSingle.single Λ s).g22 x = _
        rw [PositiveSingle.g22_eq hl sp hs1 hx]
        simp [horizonData]
    refine ⟨d, reg, vac, identify hl reg vac (fun _ _ => rfl) ?_⟩
    change (PositiveSingle.single Λ s).gamma 0 *
      (PositiveSingle.single Λ s).determinant 0 = _
    unfold OrbitData.determinant
    rw [PositiveSingle.g22_eq hl sp hs1 (by norm_num : (0:ℝ) ∈ J)]
    have pp := (reg.angular_positive 0 (by norm_num)).1.ne'
    change angular Λ (Λ*(s-1)) 1 s 0 ≠ 0 at pp
    simp only [PositiveSingle.single]
    field_simp
    ring
  · obtain ⟨om,k,hk,ho,reg⟩ := strict_axes hl hs hs1 strict
    obtain ⟨_,_,_,fl⟩ := PositiveFlow.flow hl hs hs1 strict.le hns hk ho
    have vac := vacuum_of_flow fl
    refine ⟨_,reg,vac,identify hl reg vac (fun _ _ => rfl) ?_⟩
    rw [horizonData_det _ _ _ _ (fl.posP 0 (by norm_num)).ne']
    simp [horizonData]

/-- Necessary and sufficient range expressed by the two actual orbit
functions alone. The inequality s ≥ 0 fixes the ordering of the axes. -/
theorem classification (hl : 0 < Λ) (hs : 0 ≤ s) :
    (∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧
      VacuumEquations Λ (-1) 1 d ∧
      EqOn d.gamma (fun x => 1+s*x) I ∧
      (∀ x ∈ I, d.gamma x * d.determinant x = (1-x^2)*(t+3*Λ+Λ*s*x))) ↔
    s < 1 ∧ Λ*s ≤ t+Λ ∧ 0 < t+Λ := by
  constructor
  · rintro ⟨d,r,v,hg,hq⟩
    have p := identify (c := t) hl r v hg (by simpa using hq 0 (by norm_num))
    simpa [abs_of_nonneg hs] using And.intro p.positive (And.intro p.bound p.rotating)
  · rintro ⟨hs1,ht,hns⟩
    obtain ⟨d,r,v,p⟩ := sufficient hl (show Domain Λ s t from ⟨hs,hs1,ht,hns⟩)
    exact ⟨d,r,v,p.warp, by simpa using p.radial⟩

#check PositiveReduction.positive_affine
#check necessary
#check sufficient
#check unique_gram
#check classification
#print axioms sufficient
#print axioms classification
end PC3461.Positive
end
