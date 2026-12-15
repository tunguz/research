import EvansJoin
import EvansAlignment
import EvansScaledI
import EvansScaledO

/-! Verified radial crossing and the separate change of dependent variables.
The geometric hypotheses for full matching remain visible. -/
set_option autoImplicit false
open Set
noncomputable section
namespace PC3461.Evans

theorem coefficient_identity (b : Side) (s : Rate) {y : ℝ} (hy : 0 < y) (i j : Fin 20) :
    let x := Symbol.arg b y
    let T := Pack.system b s
    let g := Pack.value T.g x
    (if i = j then Symbol.logarithmic b s y i else 0) * g +
      Symbol.diagonal b s y i * (Symbol.orientation b * x) * Pack.value (T.a i j) x =
      Symbol.coeff y (w s) i j * Symbol.diagonal b s y j * g := by
  apply Symbol.pointwise s hy _ j
  cases b
  · exact Symbol.alignedI _
  · exact Symbol.alignedO _

abbrev innerPlane := (Pack.family .inner).output
abbrev outerPlane := (Pack.family .outer).output

theorem verified_crossing :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ 354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧
      ∃ v : Ix → ℝ, v ≠ 0 ∧ (matching σ (innerPlane σ) (outerPlane σ)).mulVec v = 0 := by
  obtain ⟨σ,hs,v,hv,hz⟩ := Pack.radial_crossing
  exact ⟨σ,hs,bracket.1.trans hs.1,(time_scale hs).1,(time_scale hs).2.1,v,hv,hz⟩

theorem verified_matching
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (innerPlane σ) (outerPlane σ)) :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ Matched (w σ) (innerPlane σ) (outerPlane σ) ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧ Real.exp (σ * (1/σ)) = Real.exp 1 :=
  kerr_matching Pack.radial_bounds he

#print axioms coefficient_identity
#print axioms verified_crossing
#print axioms verified_matching
end PC3461.Evans
