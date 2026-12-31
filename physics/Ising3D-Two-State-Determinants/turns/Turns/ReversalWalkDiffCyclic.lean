import Turns.ReversalWalkDiff
import Turns.CycleRowDivided
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Integral derivative of the cyclic rows

The cyclic axis rotations and the even sign changes already act transitively
on rays. Realize the channel variables over the Gaussian integers and apply
the marked transition lemma there. Coefficientwise integer divisibility
then descends by taking real parts.
-/
noncomputable section
namespace Turns.CycleRow
open Walk MvPolynomial

private def back (u : Ray) : Cube.G :=
  (Cube.liftAxes (Equiv.addRight u.1) * (if u.2 then 1 else Cube.flip 1))⁻¹

private theorem back_start : ∀ u : Ray, Cube.rayPerm (back u) u = Reversal.start := by
  decide +kernel

private theorem back_preserves : ∀ u v w : Ray,
    (Cube.rayPerm (back u) w).1 = (Cube.rayPerm (back u) v).1 + 1 ↔
    w.1 = v.1 + 1 := by
  decide +kernel

private theorem symm_rule {R : Type*} (A C M N : Mat R) (u : Ray) :
    ∃ g : Cube.G, Cube.rayPerm g u = Reversal.start ∧ ∀ v w,
      rule A C (cyclicTurns M N) (Cube.rayPerm g v) (Cube.rayPerm g w) =
        rule A C (cyclicTurns M N) v w := by
  refine ⟨back u, back_start u, ?_⟩
  intro v w
  have hr : rev (Cube.rayPerm (back u) v) = Cube.rayPerm (back u) (rev v) :=
    (Cube.rotate_rev _ _).symm
  simp only [rule, hr, (Cube.rayPerm (back u)).injective.eq_iff, cyclicTurns, back_preserves]

private abbrev G := MvPolynomial Residue.Var GaussianInt

private theorem descend {n : ℕ} {f : ZPoly}
    (hd : (n : G) ∣ map (Int.castRingHom GaussianInt) f) : (n : ZPoly) ∣ f := by
  rw [← map_natCast (C : GaussianInt →+* G), C_dvd_iff_dvd_coeff] at hd
  rw [← map_natCast (C : ℤ →+* ZPoly), C_dvd_iff_dvd_coeff]
  intro d
  specialize hd d
  rw [coeff_map] at hd
  exact (Zsqrtd.intCast_dvd_intCast (d := -1) (n : ℤ) (f.coeff d)).mp (by
    rw [Int.cast_natCast]
    exact hd)

theorem T_pderiv (n : ℕ) (j : Residue.Var) : (n : ZPoly) ∣ pderiv j (T n) := by
  let i : G := C (Zsqrtd.sqrtd (d := -1))
  have hi : i ^ 2 = -1 := by
    unfold i
    rw [pow_two, ← map_mul, Zsqrtd.dmuld]
    simp
  have hm := moment_row (X : Residue.Var → G) i 1 (X .d) hi (one_mul _) n
  unfold blocks at hm
  have hd := Reversal.Differential.rooted_partial _ (symm_rule _ _ _ _) j n _ hm
  have he : (map (Int.castRingHom GaussianInt) : ZPoly →+* G) =
      eval₂Hom (Int.castRingHom G) X := by
    rw [map_eq_eval₂Hom_C_comp, Subsingleton.elim
      (C.comp (Int.castRingHom GaussianInt) : ℤ →+* G) (Int.castRingHom G)]
  rw [← he, pderiv_map] at hd
  exact descend hd

end Turns.CycleRow
