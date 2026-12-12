import DistancePull
import PolarResult
import GlobalResolution
import KerrCompletion

/- Reduction from the proper-distance horizon equation with Cartesian axis data to the completed normalized Gaussian null chart. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

open AdSGeometry Global

def inputMap (k : Raw) (d : OrbitData) (A : Mat) :=
  proper k ∘ Section.apply d A

def outputMap (k : Raw) (d : OrbitData) (A : Mat) :=
  Section.back d A ∘ volume k

variable {A : Mat} {z : W5}

theorem chart_forward (g : k.Geometry) (hm : A.det=1) (hz : ξ z ∈ Ioo 0 k.b) :
    ξ (inputMap k g.data A z) ∈ Ioo 0 k.L ∧
    outputMap k g.data A (inputMap k g.data A z) = z ∧
    ContDiffAt ℝ ∞ (inputMap k g.data A) z := by
  obtain ⟨hp,he,hs⟩ := coordinates g (z:=Section.apply g.data A z) hz
  obtain ⟨el,_,sa,_⟩ := reversible g.regular hm hz
  refine ⟨hp,?_,hs.comp z sa⟩
  simp only [inputMap,outputMap,Function.comp_apply,he,el]

theorem chart_inverse (g : k.Geometry) (hm : A.det=1) (hz : ξ z ∈ Ioo 0 k.L) :
    ξ (outputMap k g.data A z) ∈ Ioo 0 k.b ∧
    inputMap k g.data A (outputMap k g.data A z) = z ∧
    ContDiffAt ℝ ∞ (outputMap k g.data A) z := by
  obtain ⟨hp,he,hs⟩ := reverse g hz
  obtain ⟨_,er,_,sb⟩ := reversible g.regular hm hp
  refine ⟨hp,?_,sb.comp z hs⟩
  simp only [inputMap,outputMap,Function.comp_apply,er,he]

theorem input_pull (g : k.Geometry) (hm : A.det=1)
    (p : Norm.Frame Λ 0 k.b (change A g.data)) (hz : ξ z ∈ Ioo 0 k.b)
    (he : generator g.data (Raw.Geometry.beta k) (ξ z) = A.col 0)
    (fo : (change A g.data).hAngular (ξ z) = Aᵀ *ᵥ Raw.Geometry.beta k (ξ z)) (u : W5) :
    gaussian Λ k (inputMap k g.data A z) (D (inputMap k g.data A) z u) =
      Norm.metric (change A g.data) p.c z u u := by
  have hp : ξ (Section.apply g.data A z) ∈ Ioo 0 k.b := hz
  have h := (coordinates g hp).2.2.differentiableAt (by simp)
  have s := (reversible g.regular hm hz).2.2.1.differentiableAt (by simp)
  unfold inputMap D
  rw [fderiv_comp z h s,ContinuousLinearMap.comp_apply,Function.comp_apply]
  exact (pull_inv Λ g hp _).trans (Section.pullback g.regular hm p hz he fo u)

theorem realization (i : Input k) (e : Equation Λ k) (hl : Λ < 0) :
    ∃ (A : Mat) (p : Norm.Frame Λ 0 k.b (change A i.data)),
      A.det = 1 ∧ RegularSphericalData 0 k.b (change A i.data) ∧
      VacuumEquations Λ 0 k.b (change A i.data) ∧
      RegularAxis 0 k.b 0 (change A i.data) (A⁻¹ *ᵥ i.left.u) ∧
      RegularAxis 0 k.b k.b (change A i.data) (A⁻¹ *ᵥ i.right.u) ∧
      Resolution.Complete Λ p.space ∧
      (∀ y, ξ y ∈ Ioo 0 k.L → ξ (outputMap k i.data A y) ∈ Ioo 0 k.b ∧
        inputMap k i.data A (outputMap k i.data A y) = y ∧
        ContDiffAt ℝ ∞ (outputMap k i.data A) y) ∧
      ∀ z, ξ z ∈ Ioo 0 k.b → ξ (inputMap k i.data A z) ∈ Ioo 0 k.L ∧
        outputMap k i.data A (inputMap k i.data A z) = z ∧
        ContDiffAt ℝ ∞ (inputMap k i.data A) z ∧
        ∀ u, gaussian Λ k (inputMap k i.data A z) (D (inputMap k i.data A) z u) =
          (Ricci.scaled (-Λ)⁻¹ p.space.chart).g (p.change z) (D p.change z u) (D p.change z u) := by
  obtain ⟨A,hm,he,fo,la,ra,reg,vac⟩ := e.choose i.geometry hl
  obtain ⟨p,full,pb,_⟩ := Resolution.from_original hl reg vac
  refine ⟨A,p,hm,reg,vac,la,ra,full,fun _ hy => chart_inverse i.geometry hm hy,fun z hz => ?_⟩
  obtain ⟨hp,hb,hs⟩ := chart_forward i.geometry hm hz
  exact ⟨hp,hb,hs,fun u => (input_pull i.geometry hm p hz (he _ hz)
    (fo _ (Ioo_subset_Icc_self hz)) u).trans (pb z hz u u).symm⟩

#print axioms chart_forward
#print axioms chart_inverse
#print axioms input_pull
#print axioms realization
end PC3461.Distance
end
