import Turns.ReversalPolesScale
import Turns.ReversalMomentProject

/-!
# Homogeneous parameter rows give logarithmic data

Use one marker of norm below one to encode all small parameters by integral
polynomials. The evaluated coefficient of marker degree m has norm at most
‖t‖^m independently of the trace order. Each individual trace row, meanwhile,
is the evaluation of a polynomial and therefore has finite support.
-/

noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles Filter MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure Marker (Y : Pt K) where
  t : K
  small : ‖t‖ < 1
  y : Fin 8 → Polynomial (integers K)
  eval : ∀ i, Polynomial.eval₂ (integers K).subtype t (y i) = Y i

variable {Y : Pt K}

def Marker.poly (M : Marker Y) (n : ℕ) : Polynomial (integers K) :=
  eval₂Hom (Int.castRingHom _) M.y (reduced (2*n))

theorem Marker.trace_eval (M : Marker Y) (n : ℕ) :
    Polynomial.eval₂ (integers K).subtype M.t (M.poly n) =
      eval₂Hom (Int.castRingHom K) Y (reduced (2*n)) := by
  let φ := Polynomial.eval₂RingHom (integers K).subtype M.t
  have hy : (fun i => φ (M.y i)) = Y := funext M.eval
  change φ (eval₂Hom (Int.castRingHom _) M.y (reduced (2*n))) = _
  rw [map_eval₂Hom, hy, Subsingleton.elim (φ.comp (Int.castRingHom _)) (Int.castRingHom K)]

theorem Marker.trace_sum (M : Marker Y) (n : ℕ) :
    HasSum (fun m => (((M.poly n).coeff m) : K) * M.t^m)
      (eval₂Hom (Int.castRingHom K) Y (reduced (2*n))) := by
  rw [← M.trace_eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply hasSum_sum_of_ne_finset_zero
  intro m hm
  rw [Polynomial.notMem_support_iff.mp hm, ← ValuationSubring.subtype_apply, map_zero, zero_mul]

theorem Marker.uniform (M : Marker Y) (m n : ℕ) :
    ‖(((M.poly n).coeff m) : K) * M.t^m‖ ≤ ‖M.t‖^m := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ((M.poly n).coeff m).property

/-- The homogeneous coefficient identity suffices for the principal-part
projection, including uniformity in all positive trace orders. -/
def Marker.data (M : Marker Y) (f : ℕ → K[T;T⁻¹])
    (hf : ∀ m n : ℕ, 0 < n → traceCoeff (f m) n = (((M.poly n).coeff m) : K) * M.t^m) :
    LogData Y ℕ where
  f := f
  small ε hε := by
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε M.small
    filter_upwards [eventually_ge_atTop m] with i hi n
    rcases n.eq_zero_or_pos with rfl|hn
    · simpa [traceCoeff] using hε
    rw [hf i n hn]
    exact (M.uniform i n).trans_lt
      ((pow_le_pow_of_le_one (norm_nonneg _) M.small.le hi).trans_lt hm)
  rows n hn := by
    simp only [fun m => hf m n hn]
    exact M.trace_sum n

end Turns.ReversalMoment
