import Ising.Shared.Foundations.Prelude

/-! # Cubic-lattice Fourier conventions for Appendix A

The zero mode is omitted by real or complex division by zero at the origin.
The grid uses consecutive integer representatives centered at zero.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Real

abbrev Momentum := Fin 3 → ℝ
abbrev Site := Fin 3 → ℤ

def zone : Set Momentum := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

def symbol (k : Momentum) : ℝ := 2 * ∑ i, (1 - Real.cos (k i))

def integrand (x : Site) (k : Momentum) : ℂ :=
  Complex.exp (Complex.I * (↑(∑ i, k i * (x i : ℝ)) : ℂ)) / (symbol k : ℂ)

def D (x : Site) : ℂ := (∫ k in zone, integrand x k) / ((2 * Real.pi : ℝ)^3 : ℝ)

def mesh (L : ℕ) (m : Fin 3 → Fin L) : Momentum :=
  fun i => 2 * Real.pi * ((m i).val - ((L / 2 : ℕ) : ℝ)) / L

def meshSum (L : ℕ) (x : Site) : ℂ :=
  (∑ m : Fin 3 → Fin L, integrand x (mesh L m)) / ((L : ℂ)^3)

end Magnetization.Fourier
