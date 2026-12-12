import WalkBoundary
import NormalMetric
import DistanceResolution

/- The horizon equation in arbitrary smooth coordinates, including the Gaussian null potential. Its three basis directions are constant angular radians and one ordinary real coordinate. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

def basis : Idx → Domain
  | none => (0,1)
  | some i => (radians i,0)

def diff (i : Idx) (f : Domain → ℝ) (x : Domain) :=
  deriv (fun r : ℝ => f (x + r • basis i)) 0

structure Components where
  g : Domain → Matrix Idx Idx ℝ
  h : Domain → Idx → ℝ

namespace Components
variable (c : Components)

def Γ (x : Domain) (m i j : Idx) :=
  (∑ l : Idx, (c.g x)⁻¹ m l *
    (diff i (fun u => c.g u j l) x + diff j (fun u => c.g u i l) x -
     diff l (fun u => c.g u i j) x)) / 2

def ric (x : Domain) (i j : Idx) : ℝ :=
  (∑ m : Idx, diff m (fun y => c.Γ y m i j) x) -
    diff j (fun y => ∑ m : Idx, c.Γ y m m i) x +
    (∑ l : Idx, (∑ m : Idx, c.Γ x m m l) * c.Γ x l i j) -
    ∑ m : Idx, ∑ l : Idx, c.Γ x m j l * c.Γ x l m i

def cov (x : Domain) (i j : Idx) : ℝ :=
  diff i (fun y => c.h y j) x - ∑ m : Idx, c.Γ x m i j * c.h x m

def Equation (Λ : ℝ) (x : Domain) :=
  ∀ i j : Idx, c.ric x i j =
    c.h x i * c.h x j / 2 - (c.cov x i j + c.cov x j i)/2 + Λ * c.g x i j

def coefficient (Λ : ℝ) (x : Domain) :=
  (∑ i : Idx, ∑ j : Idx, (c.g x)⁻¹ i j * (c.h x i * c.h x j - c.cov x i j))/2 + Λ
end Components

def pull (g : T → T →L[ℝ] T →L[ℝ] ℝ) (h : T → T →L[ℝ] ℝ) (f : Domain → T) : Components :=
  ⟨fun x => Matrix.of fun i j => g (f x) (fderiv ℝ f x (basis i)) (fderiv ℝ f x (basis j)),
   fun x i => h (f x) (fderiv ℝ f x (basis i))⟩

/-- Test the full coordinate Ricci and covariant derivative in every
smooth local coordinate system, without a gauge or symmetry restriction. -/
def Vacuum (a : MetricAtlas H) (Λ : ℝ) (F : H → ℝ) :=
  ∀ (p : H) (u : Domain) (f : Domain → T), f u ∈ (a.coord p).source →
    ContDiffAt ℝ ∞ f u → Function.Bijective (fderiv ℝ f u) →
      (pull (a.g p) (a.h p) f).Equation Λ u ∧
      F (a.coord p (f u)) = (pull (a.g p) (a.h p) f).coefficient Λ u

theorem diff_local {x : Domain} {f : Domain → ℝ} {g : ℝ → ℝ} (i : Idx)
    (e : ∀ᶠ y in 𝓝 x, f y = g y.2) : diff i f x = partialD i g x.2 := by
  have c : ContinuousAt (fun t : ℝ => x + t • basis i) 0 := by fun_prop
  have h : Tendsto (fun t : ℝ => x+t • basis i) (𝓝 0) (𝓝 x) := by simpa using c.tendsto
  have s : (fun t : ℝ => f (x+t • basis i)) =ᶠ[𝓝 0] fun t => g (x+t • basis i).2 :=
    h.eventually e
  rw [diff,s.deriv_eq]
  cases i
  · simpa [basis,partialD] using deriv_comp_const_add g x.2 0
  simp [basis,partialD]

#print axioms diff_local
end PC3461.Intrinsic
end
