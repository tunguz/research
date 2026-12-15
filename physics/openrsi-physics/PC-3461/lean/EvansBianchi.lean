import EvansConstraints
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial propagation of the Kerr constraints

Write t = y / x, with x = y + 7/5. The junction y = 1 is t = 5/12.
Rows 0–3 are the four tangential Bianchi densities. The normal density
in row 4 is conserved after the tangential rows vanish. Constant row
normalizations are chosen to reproduce the junction constraint matrix.
The identities and end decay of these densities are the geometric inputs.
-/
open Filter Set Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans

structure Bianchi (F : Filter ℝ) (u : ℝ) (Z : Matrix (Fin 20) (Fin 5) ℝ) where
  D : ℝ → Matrix (Fin 5) (Fin 5) ℝ
  atJunction : D (5/12) = Junction.fullConstraints u * Z
  decay : ∀ i j, Tendsto (fun t => D t i j) F (𝓝 0)
  tangential : ∀ i, i ≠ 4 → ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun s => D s i j) 0 t
  normal : (∀ i, i ≠ 4 → ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, D t i j = 0) →
    ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => D s 4 j) 0 t

namespace Bianchi

variable {F : Filter ℝ} [F.NeBot] {u : ℝ} {Z : Matrix (Fin 20) (Fin 5) ℝ}

private theorem vanish_row {f : ℝ → ℝ} (hf : ∀ᶠ t in F, t ∈ Ioo (0 : ℝ) 1)
    (h0 : Tendsto f F (𝓝 0))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 t) :
    ∀ t ∈ Ioo (0 : ℝ) 1, f t = 0 := by
  intro t ht
  have he : ∀ᶠ s in F, f s = f t := hf.mono fun _ hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun _ hx => (hd _ hx).deriv) hs ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)) h0

/-- Every constraint density vanishes throughout the open exterior. -/
theorem densities (b : Bianchi F u Z) (hf : ∀ᶠ t in F, t ∈ Ioo (0 : ℝ) 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, b.D t = 0 := by
  have htang : ∀ i, i ≠ 4 → ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, b.D t i j = 0 :=
    fun i hi j => vanish_row hf (b.decay i j) (b.tangential i hi j)
  intro t ht
  ext i j
  by_cases h : i = 4
  · subst i
    exact vanish_row hf (b.decay 4 j) (b.normal htang j) t ht
  · exact htang i h j t ht

/-- The complete 20-entry column data obey all five junction constraints. -/
theorem vanish (b : Bianchi F u Z) (hf : ∀ᶠ t in F, t ∈ Ioo (0 : ℝ) 1) :
    Junction.fullConstraints u * Z = 0 := by
  rw [← b.atJunction]
  exact b.densities hf (5/12) (by norm_num)

#print axioms densities
#print axioms vanish

end Bianchi
end PC3461.Evans
