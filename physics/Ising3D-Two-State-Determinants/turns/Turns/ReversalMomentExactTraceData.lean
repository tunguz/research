import Turns.ReversalMomentExactTraceParams
import Turns.ReversalMomentAxisLaurentBonds
import Turns.ReversalMomentResidueSubstLog

/-!
# Actual all-order Laurent data for the last pole

The marker gives uniform smallness of the Euler rows. The phase map and
two-variable logarithm transfer those rows to Laurent polynomials in τ.
The coordinates recorded here are integral ratios before evaluation of
the marker. In particular the construction never imposes a bound on the
ramification index or a cutoff on the trace order.
-/

noncomputable section
namespace Turns.ReversalMoment
open LastPole.Tensor PowerSeries
open Reversal.Poles (integers)
open scoped LaurentPolynomial

def Cone.raw {K : Type*} [Field K] [CharZero K] (x j q p e g b : K) (m : ℕ) : K[T;T⁻¹] :=
  LaurentPolynomial.C (-(1:K)/3) * Cone.project (coeff m (logOf (Cone.symbol x j q p e g b)))

namespace Marker
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {r j q p e g b : K}

private def Model (M : Marker (point r j q p e g b)) (D : LogData (point r j q p e g b) ℕ) : Prop :=
  ∃ x j' q' p' e' g' b' : integers K,
    M.t*(x : K) = 1-2*r ∧ M.t*(j' : K) = j ∧ M.t*(q' : K) = q ∧ M.t*(p' : K) = p ∧
    M.t*(e' : K) = e ∧ M.t*(g' : K) = g ∧ M.t*(b' : K) = b ∧
    ∀ m, D.f m = LaurentPolynomial.C (-(M.t^m / 3)) *
      Cone.project (coeff m (logOf (Cone.symbol (x:K) (j':K) (q':K) (p':K) (e':K) (g':K) (b':K))))

private theorem assemble (M : Marker (point r j q p e g b)) (hc : Centered M) :
    ∃ D, Model M D := by
  obtain ⟨_, h, x, j', q', p', e', g', b', hh, hy⟩ := hc
  let f (m : ℕ) : K[T;T⁻¹] := LaurentPolynomial.C (-(M.t^m / 3)) *
    Cone.project (coeff m (logOf (Cone.symbol (x:K) (j':K) (q':K) (p':K) (e':K) (g':K) (b':K))))
  have hf (m n : ℕ) (_ : 0 < n) :
      coeff n (Decay.expand (f m)) =
        -(M.t^m / 3) * (coeff m (coeff (2*n) (logOf M.axisSeries))).coeff 0 := by
    have ec (a : K) : Decay.expand (LaurentPolynomial.C a) = C a := by
      rw [Decay.expand, LaurentPolynomial.eval₂_C]
    dsimp only [f]
    rw [map_mul, ec, coeff_C_mul, Cone.project_bonds,
      Cone.log_match M h x j' q' p' e' g' b' hh hy]
  obtain ⟨hx,hj,hq,hp,he,hg,hb⟩ := M.identify h x j' q' p' e' g' b' hh hy
  exact ⟨M.dataOfLog f hf, x,j',q',p',e',g',b', hx,hj,hq,hp,he,hg,hb,fun _ => rfl⟩

def logData (M : Marker (point r j q p e g b)) (hc : Centered M) : LogData (point r j q p e g b) ℕ :=
  Classical.choose (assemble M hc)

theorem formula (M : Marker (point r j q p e g b)) (hc : Centered M) :
  ∃ x j' q' p' e' g' b' : integers K,
    M.t*(x : K) = 1-2*r ∧ M.t*(j' : K) = j ∧ M.t*(q' : K) = q ∧ M.t*(p' : K) = p ∧
    M.t*(e' : K) = e ∧ M.t*(g' : K) = g ∧ M.t*(b' : K) = b ∧
    ∀ m, (M.logData hc).f m = LaurentPolynomial.C (-(M.t^m / 3)) *
      Cone.project (coeff m (logOf (Cone.symbol (x:K) (j':K) (q':K) (p':K) (e':K) (g':K) (b':K)))) :=
  Classical.choose_spec (assemble M hc)

end Marker
end Turns.ReversalMoment
