import OriginalSpatial

/- The action sweep has invertible differential as a map of five-dimensional charts. Angles are measured in radians and the action in turns. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def args : E →L[ℝ] Domain := LinearMap.toContinuousLinearMap
  { toFun := fun x => (turnsRad x,ξ x)
    map_add' _ _ := by simp [turnsRad,add_div]
    map_smul' _ _ := by simp [turnsRad,mul_div_assoc] }

def sweep (f : Domain → Action.T) (x : E) := flatten (v x,r x,f (args x))

theorem vectors (x : E) : args x = ξ x • Intrinsic.basis none +
    θ x • Intrinsic.basis (some 0) + η x • Intrinsic.basis (some 1) := by
  change (turnsRad x,ξ x) = _
  ext <;> simp [turnsRad,Intrinsic.basis,radians,div_eq_mul_inv]

variable {p : H} {x : E} {w : Torus} {f : Domain → Action.T}

namespace Spatial
variable (b : Spatial A k w (args x) p f)
include b

theorem diff : DifferentiableAt ℝ (sweep f) x :=
  flatten.differentiableAt.comp x (v.differentiableAt.prodMk
    (r.differentiableAt.prodMk ((b.smooth.differentiableAt (by simp)).comp x args.differentiableAt)))

theorem deriv (u : E) : Jac (sweep f) x u = flatten (v u,r u,fderiv ℝ f (args x) (args u)) :=
  DFunLike.congr_fun (flatten.hasFDerivAt.comp x (v.hasFDerivAt.prodMk (r.hasFDerivAt.prodMk
    (((b.smooth.differentiableAt (by simp)).hasFDerivAt).comp x args.hasFDerivAt)))).fderiv u

theorem onto : Function.Surjective (Jac (sweep f) x) := by
  have h : Function.Injective (Jac (sweep f) x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u m
    rw [b.deriv,← map_zero flatten] at m
    obtain ⟨i,j,l⟩ : v u=0 ∧ r u=0 ∧ fderiv ℝ f (args x) (args u)=0 :=
      ⟨congrArg Prod.fst (flatten.injective m),congrArg (fun z => z.2.1) (flatten.injective m),
        congrArg (fun z => z.2.2) (flatten.injective m)⟩
    have e := b.rank.1 (l.trans (map_zero _).symm)
    change ((θ u/(2*Real.pi),η u/(2*Real.pi)),ξ u)=(0:Domain) at e
    have nz : 2*Real.pi≠0 := by positivity
    simp [div_eq_zero_iff,nz] at e
    apply Original.ext
    · simpa
    · simpa
    change (ξ u,(⟨θ u,η u⟩:ℂ))=_
    rw [e.2,e.1.1,e.1.2]
    rfl
  exact LinearMap.surjective_of_injective (f:=(Jac (sweep f) x).toLinearMap) h

theorem represents : ∀ᶠ y in 𝓝 x, project A p (sweep f y) = position k w y := by
  filter_upwards [args.continuous.continuousAt.eventually b.point] with y hy
  exact congrArg (fun z => (v y,r y,z)) hy
end Spatial

#print axioms vectors
#print axioms Spatial.diff
#print axioms Spatial.deriv
#print axioms Spatial.onto
#print axioms Spatial.represents
end PC3461.Original
end
