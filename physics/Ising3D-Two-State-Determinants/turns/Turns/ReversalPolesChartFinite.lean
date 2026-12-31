import Turns.ReversalPolesChartWeight
import Turns.ReversalPolesChartBPlus
import Turns.ReversalPolesChartBMinus
import Turns.ReversalPolesChartEPlus
import Turns.ReversalPolesChartEMinus

/-!
# Certified r=0 chart reduction

The four unit memberships and base restriction on the r=0 branch use
only the eight displayed archive rows. Verification of the r=1 radical
memberships and the connection of the archive to the invariant walks
remain separate hypotheses.
-/
noncomputable section
namespace Turns.Reversal.Poles.Finite

theorem archive_zero {R : ℕ → Poly} (h : ArchiveRows R) : ZeroChartChecks R where
  b_unit s := by cases s; exact BMinus.unit h; exact BPlus.unit h
  e_unit s := by cases s; exact EMinus.unit h; exact EPlus.unit h
  base := base_eq h

theorem chart_checks {R : ℕ → Poly} (h : ArchiveRows R)
    (hr : RadicalChecks (subIdeal R rChart)) : ChartChecks R :=
  ⟨(archive_zero h).b_unit, (archive_zero h).e_unit, (archive_zero h).base, hr⟩

/-- On the ten explicit equations (the fourth and sixth rows together with
the eight archive rows), every zero on r = 0 belongs to the first stratum. -/
theorem concrete_zero {K : Type*} [Field K] [CharP K 3] {p : Pt K}
    (ho : Ordinary concrete p) (hr : p 2 = 0) : Stratum1 p :=
  ho.at_zero concrete_homogeneous (archive_zero concrete_archive) hr

theorem stratum_one {K : Type*} [Field K] [CharP K 3] {p : Pt K} {R : ℕ → Poly}
    (ho : Ordinary R p) (h : ArchiveRows R) (hr : p 2 = 0) : Stratum1 p :=
  concrete_zero (restrict_archive ho h) hr

theorem classify {K : Type*} [Field K] [CharP K 3] {p : Pt K} {R : ℕ → Poly}
    (ho : Ordinary R p) (hh : OrdinaryHomogeneous R) (h : ArchiveRows R)
    (hr : RadicalChecks (subIdeal R rChart)) :
    Stratum1 p ∨ Stratum2 p ∨ Isolated p :=
  ho.classify hh (chart_checks h hr)

end Turns.Reversal.Poles.Finite
