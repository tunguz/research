import UniqueCFT.Lattice.Overlap.Truncation
import IsingI.Shell.Monotone
import IsingI.Wall.Basic

/-! Periodic cubes at critical coupling. The directed-coupling
convention in DSS counts each positive step once, with no factor 1/2.
The applied field is in reduced units. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

/-- Spin sites of a cubic torus of period n. -/
abbrev T (n : ℕ) := Fin 3 → ZMod n

/-- The three forward edges, retaining multiplicities. -/
def J (n : ℕ) (x y : T n) : ℝ :=
  ∑ i : Fin 3, if y = x + Pi.single i 1 then criticalBeta else 0

def Z (n : ℕ) [NeZero n] (h : ℝ) := part (J n) (fun _ => h)
def lp (n : ℕ) [NeZero n] (h : ℝ) := Real.log (Z n h)
def pres (n : ℕ) [NeZero n] (h : ℝ) := lp n h / (n : ℝ)^3

/-- Reduced log partition function per spin, extended by zero at n = 0. -/
def pressure (h : ℝ) (n : ℕ) := if _hn : n = 0 then 0 else
  letI : NeZero n := ⟨_hn⟩
  pres n h

def embed (n : ℕ) (x : T n) (z : Site) : T n := fun i => x i + (z i : ZMod n)

theorem card_T (n : ℕ) [NeZero n] : Fintype.card (T n) = n^3 := by
  simp [T, ZMod.card]
end Ising3D.Per
