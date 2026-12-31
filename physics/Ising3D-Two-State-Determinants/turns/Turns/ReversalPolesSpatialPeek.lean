import Turns.ReversalPolesRead
import Mathlib.Algebra.MvPolynomial.Basic
import Turns.ReversalStraightMarkRead

/-! # A marked monomial in the straight expansion

The active phase exponents are prescribed by the monomial. The passive
phases contribute exactly their zero coefficient. In particular no
infinite exchange of phase and parameter sums is necessary.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset ProjectionMoments Mark.Projection
open scoped PowerSeries LaurentPolynomial

variable {K : Type*} [CommRing K]

def height (b : Exp) : ℤ := (b 0:ℤ)+b 1+b 2+b 3+b 4

def stamp (u : Mark.Deg) (e : Exponents) (z : ℤ) : ℤ :=
  2*z + 2*height u.1 + e.1 + e.2.1 + e.2.2

def mono (u : Mark.Deg) (e : Exponents) (z : ℤ) (a : K)
    (A : LaurentSeries (Phase K)) : Graded (Phase K) :=
  PowerSeries.C (HahnSeries.single (stamp u e z)
    (AddMonoidAlgebra.single e (MvPolynomial.monomial (cutIndex u.1) a)) * A) *
    PowerSeries.X ^ u.1 5

structure AxisRead (m : ℕ) (u : Mark.Deg) (A : LaurentSeries (Phase K)) : Prop where
  zero : ∀ e, passive m e → e ≠ 0 → ∀ j : ℤ, ((A.coeff j).coeff e) = 0
  coeff : ∀ j : ℤ, (A.coeff (2*j)).coeff 0 =
    if 0 ≤ j then MvPolynomial.C (PowerSeries.coeff j.toNat (ray K u)) else 0

theorem passive_sub {m : ℕ} {e d : Exponents} (he : passive m e) (hd : passive m d) :
    passive m (-e+d) := by
  exact ⟨fun h => by simp [he.1 h, hd.1 h],fun h => by simp [he.2.1 h,hd.2.1 h],
    fun h => by simp [he.2.2 h,hd.2.2 h]⟩

theorem cutIndex_eq {b d : Exp} :
    cutIndex b = cutIndex d ↔ ∀ i : Fin 5, b i.castSucc = d i.castSucc := by
  constructor
  · exact fun h i => DFunLike.congr_fun h i
  · exact fun h => Finsupp.ext h

theorem bump_iff (r : ℕ) (u : Mark.Deg) (b : Exp) :
    (bump r).1 + u.1 = b ↔ 2*r + u.1 5 = b 5 ∧ cutIndex u.1 = cutIndex b := by
  rw [cutIndex_eq]
  have hs (i : Fin 5) : (bump r).1 i.castSucc = 0 := by
    simp only [bump,Pi.single_eq_of_ne (show i.castSucc ≠ (5:Fin 6) from Fin.castSucc_ne_last i)]
  have h5 : (bump r).1 5 = 2*r := by simp [bump]
  constructor
  · intro h
    exact ⟨by simpa only [Pi.add_apply,h5] using congrFun h 5, fun i => by
      simpa only [Pi.add_apply,hs,zero_add] using congrFun h i.castSucc⟩
  · rintro ⟨h5',h⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (show (bump r).1 5 + u.1 5 = _ by rw [h5,h5']; rfl)
    · rw [Pi.add_apply,hs,zero_add,h]

theorem mono_peek (u : Mark.Deg) (e : Exponents) (z : ℤ) (a : K)
    (A : LaurentSeries (Phase K)) (j : ℕ) (i : ℤ) (d : Exponents) (b : Exp) :
    peek (mono u e z a A) j i d b =
      if j = u.1 5 then
        (MvPolynomial.monomial (cutIndex u.1) a *
          ((A.coeff (i - stamp u e z)).coeff (-e+d))).coeff (cutIndex b) else 0 := by
  rw [peek,mono,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split
  · rw [mul_one,HahnSeries.coeff_single_mul,AddMonoidAlgebra.coeff_single_mul_apply]
  · simp


end Turns.Reversal.Straight.Flux
