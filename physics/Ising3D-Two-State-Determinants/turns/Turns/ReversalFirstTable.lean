import Turns.ReversalSharedEdge

/-!
# A common integer polynomial check for all shared-eigenvalue charts

A single power of θ clears all denominators of the scaled walk by
homogeneity. We can thus formulate each table equality over an ordinary
polynomial ring, without an inverse or valuation-ring hypothesis.
-/

noncomputable section
namespace Turns.Reversal.Shared
open MvPolynomial

abbrev TableRing := MvPolynomial (Fin 5) ℤ

def cleared (θ D E r i : TableRing) (k : ℕ) : Prop :=
  val 1 (D * θ^2) (θ * r) (E * θ^2) (θ^2 * i) (2*k+4) =
    θ^(2*k+4) * homEval θ D E r i k

def PolynomialTables : Prop :=
  ∀ k ≤ 16, cleared (X 0) (X 1) (X 2) (X 3) (X 4) k

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_val (f : R →+* S) (u x r b i : R) (n : ℕ) :
    f (val u x r b i n) = val (f u) (f x) (f r) (f b) (f i) n := by
  rw [val, val, ← coe_eval₂Hom, ← coe_eval₂Hom, map_eval₂Hom]
  apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  funext j
  fin_cases j <;> simp [point, map_ofNat]

variable {K : Type*} [NormedField K]

theorem table_of_cleared {k : ℕ} (h : cleared (X 0) (X 1) (X 2) (X 3) (X 4) k)
    (θ D E r i : K) (hθ : θ ≠ 0) :
    P θ D E r i k = homEval θ D E r i k := by
  let f : TableRing →+* K := eval₂Hom (Int.castRingHom K) ![θ,D,E,r,i]
  unfold cleared at h
  have he := congrArg f h
  rw [map_val, map_one, map_mul, map_mul, map_mul, map_mul, map_mul, map_homEval] at he
  simp only [map_pow, f, eval₂Hom_X', Matrix.cons_val_zero] at he
  apply mul_left_cancel₀ (pow_ne_zero (2*k+4) hθ)
  rw [P, ← val_smul, mul_inv_cancel₀ hθ,
      show θ*(D*θ) = D*θ^2 by ring, show θ*(E*θ) = E*θ^2 by ring]
  exact he

theorem PolynomialTables.tables (h : PolynomialTables) : Tables K :=
  fun θ D E r i hθ k hk => table_of_cleared (h k (by omega)) θ D E r i hθ

end Turns.Reversal.Shared
