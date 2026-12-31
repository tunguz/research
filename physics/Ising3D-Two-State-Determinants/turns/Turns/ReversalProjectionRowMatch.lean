import Turns.ReversalProjectionRowRing
import Turns.ReversalMixedCommon

/-! # Integral lifts of the four unprojected Euler derivatives -/

noncomputable section
namespace Turns.Projection.Mixed
open PowerSeries Turns.Reversal.ProjectionMoments Pole
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]
  (φ : R →+* K) (hinj : Function.Injective φ)
  (M B P E Q : R) (z : Degree → R⟦X⟧)
def thermal (m : ℕ) (i : Degree) :=
  eRow (φ M) (φ B) (φ P) (φ E) (φ Q) m i
def traceIdentity : Prop :=
  ∀ i, -6 * PowerSeries.map φ (z i) =
    total (thermal φ M B P E Q 0 i) (thermal φ M B P E Q 1 i)
      (thermal φ M B P E Q 2 i) (thermal φ M B P E Q 3 i)

theorem integral_thermal (m : ℕ) (i : Degree) :
    ∃ g : R⟦X⟧, PowerSeries.map φ g = thermal φ M B P E Q m i := by
  have h := eRow_mem (φ M) (φ B) (φ P) (φ E) (φ Q) φ.range
    ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ m i
  have he (n : ℕ) : ∃ a : R, φ a = coeff n (thermal φ M B P E Q m i) :=
    mem_psRing.mp h n
  choose a ha using he
  exact ⟨mk a,PowerSeries.ext fun n => by rw [coeff_map,coeff_mk,ha]⟩

def liftRow (m : ℕ) (i : Degree) : R⟦X⟧ := (integral_thermal φ M B P E Q m i).choose

theorem liftRow_map (m : ℕ) (i : Degree) :
    PowerSeries.map φ (liftRow φ M B P E Q m i) = thermal φ M B P E Q m i :=
  (integral_thermal φ M B P E Q m i).choose_spec

include hinj in
theorem liftRow_zero (m : ℕ) (hm : m ≤ 3) (i : Degree) (hd : i.1 < m) :
    liftRow φ M B P E Q m i = 0 := by
  apply PowerSeries.map_injective φ hinj
  rw [liftRow_map,map_zero]
  exact eRow_zero _ _ _ _ _ _ _ hm hd

include hinj in
theorem liftRow_divided (ht : traceIdentity φ M B P E Q z) (i : Degree) :
    -6*z i = total (liftRow φ M B P E Q 0 i) (liftRow φ M B P E Q 1 i)
      (liftRow φ M B P E Q 2 i) (liftRow φ M B P E Q 3 i) := by
  apply PowerSeries.map_injective φ hinj
  simp only [total,map_mul,map_ofNat,map_neg,map_add,liftRow_map]
  exact ht i

theorem row_zero (i : Degree) (m : ℕ) (hm : m ≤ 3) (hd : i.1 < m) :
    row (φ M) (φ B) (φ P) (φ E) (φ Q) m i = 0 := by
  ext1 n
  rw [row,slice_coeff,slice_coeff,slice_coeff,packed,
    Explicit.eta_order _ _ _ _ _ _ _ _ _ _ _ hm hd,map_zero,map_zero,map_zero]

end Turns.Projection.Mixed
