import Turns.UnitIntegral
import Turns.WalkSpecialization
import Turns.EulerCyclic

/-!
# A universal integral norm for two-state walks

The exponential recurrence loses uniqueness in positive characteristic.
Choose its solution over the polynomial ring in all the block entries over
the integers, and only then specialize. This establishes functoriality down
to every residue ring without dividing by any positive integer.
-/

noncomputable section
namespace Turns.CycleExcept

open PowerSeries Walk

private abbrev Ind := State × State
private abbrev Poly := MvPolynomial Ind ℤ

private def generic : Blocks Poly :=
  fun u v => Matrix.of fun i j => MvPolynomial.X ((u, i), (v, j))

private def universal : ℕ → Poly := (Unit.exists_unit generic).choose

variable {O K : Type*} [CommRing O] [CommRing K]

private def ev (T : Blocks O) : Poly →+* O :=
  MvPolynomial.eval₂Hom (Int.castRingHom O)
    (fun ij : Ind => T ij.1.1 ij.2.1 ij.1.2 ij.2.2)

private theorem ev_generic (T : Blocks O) : mapBlocks (ev T) generic = T := by
  funext u v
  ext i j
  simp [ev, mapBlocks, generic]

/-- The constant factor of the multiplicative Laurent expansion. -/
def normSeries (T : Blocks O) : PowerSeries O :=
  mk fun n => ev T (universal n)

theorem map_normSeries (ρ : O →+* K) (T : Blocks O) :
    PowerSeries.map ρ (normSeries T) = normSeries (mapBlocks ρ T) := by
  have he : ρ.comp (ev T) = ev (mapBlocks ρ T) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev]
    · intro j
      simp [ev, mapBlocks]
  ext n
  rw [coeff_map, normSeries, normSeries, coeff_mk, coeff_mk]
  exact DFunLike.congr_fun he (universal n)

@[simp] theorem normSeries_constant (T : Blocks O) : constantCoeff (normSeries T) = 1 := by
  have hz : universal 0 = 1 := (Unit.exists_unit generic).choose_spec.1
  rw [← coeff_zero_eq_constantCoeff_apply, normSeries, coeff_mk, hz, map_one]

theorem normSeries_rec (T : Blocks O) (n : ℕ) :
    (↑(n+1 : ℕ) : O) * coeff (n+1) (normSeries T) =
      ∑ k ∈ Finset.range (n+1), -moment T (k+1) * coeff (n-k) (normSeries T) := by
  have h := congrArg (ev T) ((Unit.exists_unit generic).choose_spec.2 n)
  simp only [map_mul, map_natCast, map_sum, map_neg, map_moment, ev_generic] at h
  simp only [normSeries, coeff_mk]
  exact h

theorem normSeries_derivative (T : Blocks O) :
    mk (fun n => if n = 0 then 0 else -moment T n) * normSeries T =
        X * derivative (normSeries T) := by
  ext n
  rw [Ising3D.coeff_X_mul_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j => coeff k (mk (fun t => if t = 0 then 0 else -moment T t)) *
        coeff j (normSeries T)), Finset.sum_range_succ']
  cases n with
  | zero => simp
  | succ n => rw [normSeries_rec T n]; simp

end Turns.CycleExcept
