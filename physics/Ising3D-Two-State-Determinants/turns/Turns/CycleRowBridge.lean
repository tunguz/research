import Turns.CycleRowModel

/-!
# From polynomial congruences to the finite-place walk equations

Only polynomial equalities over the prime field remain here. A single
such calculation works for every residue extension, every choice of
a square root of minus one, and ramification of arbitrary order.
-/
noncomputable section
namespace Turns.CycleRow

open Residue CycleResidue
open MvPolynomial (eval₂Hom X)

def reduce : ZPoly →+* Poly := MvPolynomial.map (Int.castRingHom (ZMod 3))

def Congruences (rows : ℕ → Poly) (U : ZPoly) : Prop :=
  ∀ n, active 0 n →
    row rows n ^ rootExponent n = reduce (if n = 18 then U else T n)

variable {O : Type*} [CommRing O] {K : Type*} [Field K] [CharP K 3]

theorem specialize_reduce (ρ : O →+* K) (z : Var → O) (f : ZPoly) :
    atPoint (ρ ∘ z) (reduce f) = ρ (eval₂Hom (Int.castRingHom O) z f) := by
  have h : (atPoint (ρ ∘ z)).comp reduce =
      ρ.comp (eval₂Hom (Int.castRingHom O) z) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (fun j => by simp [reduce])
  exact DFunLike.congr_fun h f

theorem reduce_T (n : ℕ) : reduce (T n) = rooted (X : Var → Poly) n := by
  rw [T, map_rooted]
  congr 1; funext j; simp [reduce]

theorem traceRows_of_congruences {U : ZPoly} {rows : ℕ → Poly}
    (hU : 3 * U = T 18 - T 6 ^ 3) (hr : Congruences rows U)
    (ρ : O →+* K) {p : Fin 7 → O} {z : Var → O} {i : O}
    (h : Coordinates p i z) : TraceRows ρ rows p z := by
  let e := eval₂Hom (Int.castRingHom O) z
  refine ⟨fun n => e (T n),e U,fun n _ => (moment_coordinates h n).symm,?_,?_⟩
  · simpa only [map_mul, map_ofNat, map_sub, map_pow] using congrArg e hU
  · intro n hn
    rw [← map_pow, hr n hn, specialize_reduce]
    split <;> rfl

/-- Dividing the order-18 lift before reducing requires an identity
over the integers, or equivalently a single strengthened congruence
modulo nine. -/
theorem divided_congruence {U B W : ZPoly} (hU : 3 * U = T 18 - T 6 ^ 3)
    (hW : T 18 - T 6 ^ 3 = 3 * B ^ 3 + 9 * W) :
    reduce B ^ 3 = reduce U := by
  have he : U = B ^ 3 + 3 * W := by
    apply mul_left_cancel₀ (show (3 : ZPoly) ≠ 0 by norm_num)
    rw [hU,hW]
    ring
  rw [he, map_add, map_mul, map_pow, map_ofNat]
  have h3 : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  rw [h3,zero_mul,add_zero]

end Turns.CycleRow
