import Turns.ReversalMomentAxisProject
import Turns.ReversalMomentAxisBridge
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# From the two-axis symbol to the reduced pair contribution

The first relation is imposed only on the residues. The logarithm is
calculated over the ambient field of characteristic zero. An explicit
integral lift of its projected coefficient reduces to the pair sum.
-/

noncomputable section
namespace Turns.LastPole

open PowerSeries ReversalMoment
open scoped LaurentPolynomial
open AddMonoidAlgebra (single mapRingHom mapRingHom_single coeff_mapRingHom)

variable {R S K : Type*} [CommRing R] [Field S] [Algebra ℚ S] [Field K]

/-- The weight-zero tensor on two active axes, divided by their D factors.
The variables x,y denote the two inverse D factors, c encodes C₀, u encodes
γ+bτ and d encodes eD₃. -/
def bare (x y c u d : R) : R :=
  (1+x*c)*(1+y*c)-x*y*u^2-d*(x+y+x*y*(2*c+2*u))

theorem complete_square (x y c u d : R) :
    bare x y c u d = (1-x*(-(c-d))) * (1-y*(-(c-d))) - (u+d)^2*x*y := by
  unfold bare
  ring

/-- eD₃ at the inactive phase, with parameter degree two. -/
def inactiveD (e : R) : R[T;T⁻¹]⟦X⟧ :=
  C (single 0 (2*e) + single 1 (-e) + single (-1) (-e)) * X^2

def shift (p e : R) : R[T;T⁻¹]⟦X⟧ :=
  C (single 0 (2*p+8*e)) * X^2

def middle (b γ : R) : R[T;T⁻¹]⟦X⟧ :=
  C (single 0 b) * X + C (single 0 γ) * X^2

def argD (p e : R) := -(shift p e - inactiveD e)

def argV (e b γ : R) := middle b γ + inactiveD e

theorem symbol_form (p e b γ : R) :
    let σ := PowerSeries.map (mapVars R[T;T⁻¹])
    bare (C (leftVar R[T;T⁻¹])) (C (rightVar R[T;T⁻¹]))
        (σ (shift p e)) (σ (middle b γ)) (σ (inactiveD e)) =
      symbol (leftVar R[T;T⁻¹]) (rightVar R[T;T⁻¹]) (σ (argD p e)) (σ (argV e b γ)) := by
  dsimp only
  rw [complete_square, symbol, argD, argV, map_neg, map_sub, map_add]

theorem map_argD (ρ : R →+* K) (p e : R) :
    PowerSeries.map (mapRingHom ℤ ρ) (argD p e) = argD (ρ p) (ρ e) := by
  simp only [argD, shift, inactiveD, map_neg, map_sub, map_mul, map_pow, map_C, map_X,
    map_add, mapRingHom_single, map_ofNat]

theorem map_argV (ρ : R →+* K) (e b γ : R) :
    PowerSeries.map (mapRingHom ℤ ρ) (argV e b γ) = argV (ρ e) (ρ b) (ρ γ) := by
  simp only [argV, middle, inactiveD, map_neg, map_mul, map_pow, map_C, map_X,
    map_add, mapRingHom_single, map_ofNat]

theorem argD_residue (p e : K) (hp : 2*p+4*e = 0) :
    argD p e = pairArg e := by
  have eq : 2*p+8*e = 2*e+2*e := by linear_combination hp
  rw [argD, shift, eq, inactiveD, pairArg, tri, ← sub_mul, ← map_sub]
  congr 3
  simp only [AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_neg]
  abel

theorem argV_residue (e b γ : K) : argV e b γ = V e b γ := by
  rw [argV, middle, inactiveD, V, tri, add_assoc, ← add_mul, ← map_add,
    AddMonoidAlgebra.single_add, ← add_assoc, ← add_assoc, LaurentPolynomial.single_eq_C]

def logCT (p e b γ : S) (k : ℕ) : S :=
  let σ := PowerSeries.map (mapVars S[T;T⁻¹])
  (pairProj S[T;T⁻¹] (coeff k (-logOf
    (bare (C (leftVar S[T;T⁻¹])) (C (rightVar S[T;T⁻¹]))
      (σ (shift p e)) (σ (middle b γ)) (σ (inactiveD e)))))).coeff 0

/-- The full projected pair calculation at coefficient index k. -/
theorem logCT_lift (i : R →+* S) (ρ : R →+* K) (p e b γ : R)
    (hp : 2*ρ p+4*ρ e = 0) (k : ℕ) :
    ∃ u : R, i u = logCT (i p) (i e) (i b) (i γ) k ∧
      ρ u = pairCT (ρ e) (ρ b) (ρ γ) k := by
  have ha : constantCoeff (argD p e) = 0 := by simp [argD, shift, inactiveD]
  have hv : constantCoeff (argV e b γ) = 0 := by simp [argV, middle, inactiveD]
  obtain ⟨u,hu,hu'⟩ := log_lift (mapRingHom ℤ i) (mapRingHom ℤ ρ) ha hv k
  rw [map_argD, map_argV, ← symbol_form] at hu
  rw [map_argD, map_argV, argD_residue _ _ hp, argV_residue] at hu'
  refine ⟨u.coeff 0,?_,?_⟩
  · rw [← coeff_mapRingHom, hu]
    rfl
  · rw [← coeff_mapRingHom, hu']
    rfl

end Turns.LastPole
