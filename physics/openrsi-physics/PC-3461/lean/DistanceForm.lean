import PolarVolume
import SectionTensor

/- The metric, connection, horizon equation and potential in proper distance. Angular coordinates have not been aligned with the generator. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

/-- Exact changes of coordinates and components before imposing any equations. -/
structure Link (k : Raw) (d : OrbitData) (β : ℝ → Vec) : Prop where
  geometry : Nonempty k.Geometry
  regular : RegularSphericalData 0 k.b d
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun y => β y i) (Icc 0 k.b)
  gram : ∀ t ∈ Icc 0 k.L, k.H.gram t = d.gram (k.volume t)
  radial : ∀ t ∈ Ioo 0 k.L, k.radial t = k.density t * d.hRadial (k.volume t)
  form : ∀ t ∈ Icc 0 k.L, k.beta t = β (k.volume t)

def metric (k : Raw) (t : ℝ) : Idx → Idx → ℝ
  | none,none => 1
  | some i, some j => k.H.gram t i j
  | _,_ => 0

def inverse (k : Raw) (t : ℝ) : Idx → Idx → ℝ
  | none,none => 1
  | some i, some j => k.H.gramInverse t i j
  | _,_ => 0

def one (k : Raw) (t : ℝ) (i : Idx) := i.elim (k.radial t) (k.beta t)

def Γ (k : Raw) (t : ℝ) (m i j : Idx) : ℝ :=
  (∑ l : Idx, inverse k t m l *
    (partialD i (fun u => metric k u j l) t + partialD j (fun u => metric k u i l) t -
     partialD l (fun u => metric k u i j) t)) / 2

def ric (k : Raw) (t : ℝ) (i j : Idx) : ℝ :=
  (∑ m : Idx, partialD m (fun y => Γ k y m i j) t) -
    partialD j (fun y => ∑ m : Idx, Γ k y m m i) t +
    (∑ l : Idx, (∑ m : Idx, Γ k t m m l) * Γ k t l i j) -
    ∑ m : Idx, ∑ l : Idx, Γ k t m j l * Γ k t l m i

def cov (k : Raw) (t : ℝ) (i j : Idx) : ℝ :=
  partialD i (fun y => one k y j) t - ∑ m : Idx, Γ k t m i j * one k t m

def Equation (Λ : ℝ) (k : Raw) : Prop :=
  ∀ t ∈ Ioo 0 k.L, ∀ i j : Idx, ric k t i j =
    one k t i * one k t j / 2 - (cov k t i j + cov k t j i)/2 + Λ * metric k t i j

def coefficient (Λ : ℝ) (k : Raw) (t : ℝ) :=
  (∑ i : Idx, ∑ j : Idx, inverse k t i j * (one k t i * one k t j - cov k t i j))/2 + Λ

namespace Link
variable (l : Link k d β) (ht : t ∈ Ioo 0 k.L)
include l ht

theorem inside : k.volume t ∈ Ioo 0 k.b := by
  rw [← l.geometry.some.open_image]
  exact mem_image_of_mem k.volume ht

theorem det : k.det t = d.determinant (k.volume t) := by
  have h := l.gram t (Ioo_subset_Icc_self ht)
  have z (f : OrbitData) (y : ℝ) : f.determinant y = (f.gram y).det := by
    simp [OrbitData.determinant,OrbitData.gram,Matrix.det_fin_two,sq]
  rw [Raw.det,z,h,← z]

theorem sq_density : k.density t^2 = d.determinant (k.volume t) :=
  (Real.sq_sqrt (l.geometry.some.positive t ht).2.le).trans (l.det ht)

theorem inv : k.H.gramInverse t = d.gramInverse (k.volume t) := by
  have h := l.gram t (Ioo_subset_Icc_self ht)
  have hf (i j) := congrArg (fun m : Mat => m i j) h
  have h₁ : k.H.g11 t = d.g11 (k.volume t) := hf 0 0
  have h₂ : k.H.g12 t = d.g12 (k.volume t) := hf 0 1
  have h₃ : k.H.g22 t = d.g22 (k.volume t) := hf 1 1
  simp only [OrbitData.gramInverse,OrbitData.determinant,h₁,h₂,h₃]

theorem dgram (i j : Fin 2) :
    deriv (fun u => k.H.gram u i j) t = d.gramDerivative (k.volume t) i j * k.density t := by
  apply HasDerivAt.deriv
  have h := (gram_deriv l.regular (l.inside ht) i j).comp t (l.geometry.some.dvolume ht)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  dsimp only [Function.comp_apply]
  rw [l.gram _ (Ioo_subset_Icc_self hu)]

theorem ddensity : HasDerivAt k.density (deriv d.determinant (k.volume t)/2) t := by
  have h := (dif (smoothD l.regular) (l.inside ht)).comp t (l.geometry.some.dvolume ht)
  have e : (fun u => k.density u^2) =ᶠ[𝓝 t] (d.determinant ∘ k.volume) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using l.sq_density hu
  have hd := (l.geometry.some.density_smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
    (by simp)
  have v := (hd.hasDerivAt.fun_pow 2).unique (h.congr_of_eventuallyEq e)
  refine hd.hasDerivAt.congr_deriv ?_
  norm_num at v
  apply mul_left_cancel₀ (l.geometry.some.positive_density ht).ne'
  linear_combination v / 2
end Link

#print axioms Link.inside
#print axioms Link.sq_density
#print axioms Link.inv
#print axioms Link.dgram
#print axioms Link.ddensity
end PC3461.Distance
end
