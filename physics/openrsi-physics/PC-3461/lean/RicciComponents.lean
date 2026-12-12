import RicciTrace

/- Coordinate evaluation reconstructs a smooth bilinear metric on every chart. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global

def basis : Fin 5 → E := ![T,M,(0,0,1,0,0),e,(0,0,0,0,1)]
def coframe : Fin 5 → One := ![v,r,ξ,θ,η]

theorem decompose (z : E) : ∑ i, coframe i z • basis i = z := by
  apply coords <;> simp [Fin.sum_univ_succ,basis,coframe,T,M,e,v,r,ξ,θ,η]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → E →L[ℝ] Y} {x : E} {n : WithTop ℕ∞}

theorem reconstruct (B : E →L[ℝ] Y) :
    B = ∑ i, (ContinuousLinearMap.smulRightL ℝ E Y (coframe i)) (B (basis i)) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := congrArg B (decompose z)
  simp only [map_sum,map_smul] at h
  rw [sum_apply]
  exact h.symm

theorem smooth_of_eval (h : ∀ u, ContDiffAt ℝ n (fun y => F y u) x) :
    ContDiffAt ℝ n F x := by
  have e : F = fun y => ∑ i, (ContinuousLinearMap.smulRightL ℝ E Y (coframe i))
        (F y (basis i)) := funext fun y => reconstruct (F y)
  rw [e]
  exact ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E Y (coframe i)).contDiff.contDiffAt.comp x (h (basis i))

theorem cont_five {Z : Type} [NormedAddCommGroup Z] {A : Fin 5 → E → Z}
    (h : ∀ i, ContinuousAt (A i) x) : ContinuousAt (fun y => ∑ i, A i y) x := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact (h _).add ((h _).add ((h _).add ((h _).add (h _))))

theorem cont_of_eval (h : ∀ u, ContinuousAt (fun y => F y u) x) :
    ContinuousAt F x := by
  have e : F = fun y => ∑ i, (ContinuousLinearMap.smulRightL ℝ E Y (coframe i))
        (F y (basis i)) := funext fun y => reconstruct (F y)
  rw [e]
  exact cont_five fun i =>
    (ContinuousLinearMap.smulRightL ℝ E Y (coframe i)).continuous.continuousAt.comp (h (basis i))

variable {a : Chart}

theorem smooth_of_components (h : ∀ u w, ContDiffAt ℝ 2 (fun y => a.g y u w) x) :
    Smooth a x :=
  smooth_of_eval fun u => smooth_of_eval fun w => h u w

def raised (a : Chart) (x : E) (i : Fin 5) := (coeff a x).inverse (coframe i)
theorem Nonsingular.dual (h : Nonsingular a x) : Dual (a.g x) basis (raised a x) := by
  intro z
  change ∑ i, coeff a x ((coeff a x).inverse (coframe i)) z • basis i = z
  simp only [h.eq,decompose]

#print axioms smooth_of_components
#print axioms Nonsingular.dual
end PC3461.Ricci
end
