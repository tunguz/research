import Magnetization.Partition

/-! Complementing every spin relates the two pinned sums on the phase boundary. -/

open scoped ComplexConjugate
noncomputable section
namespace Magnetization

variable {V : Type*} [DecidableEq V] {J : V → V → ℝ}
  {s : Finset V} {v : V} {z : V → ℂ}

private theorem phase_complement {t : Finset V} (ht : t ⊆ s)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    (∏ i ∈ s \ t, z i) = (∏ i ∈ s, z i) * conj (∏ i ∈ t, z i) := by
  rw [← Finset.prod_sdiff (f := z) ht, mul_assoc, map_prod, ← Finset.prod_mul_distrib]
  have hp : ∏ i ∈ t, z i * conj (z i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Complex.mul_conj', hz i (ht hi)]
    simp
  rw [hp, mul_one]

/-- The sign accounts for the parity of the spin observable under reversal. -/
private theorem minusSum_parity (hv : v ∉ s) (hJs : ∀ i j, J i j = J j i)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (f : Finset V → ℂ) (ε : ℂ)
    (hf : ∀ t ⊆ s, f (insert v (s \ t)) = ε * conj (f t)) :
    minusSum J s v z f = ε * ((∏ i ∈ s, z i) *
      conj (configSum J s (fun i ↦ z i * (J i v : ℂ)) f)) := by
  rw [minusSum, configSum, map_sum, Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun t _ ↦ s \ t) (fun t _ ↦ s \ t)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ ht ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht))
    (fun _ ht ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)) ?_
  intro t ht
  have hs : t ⊆ s := Finset.mem_powerset.mp ht
  have hw : cutWeight J (insert v s) (insert v (s \ t)) =
      cutWeight J s t * ∏ i ∈ t, J i v := by
    have ht' : t ⊆ insert v s := hs.trans (Finset.subset_insert _ _)
    have hvt : v ∉ t := fun h ↦ hv (hs h)
    rw [← Finset.insert_sdiff_of_notMem s hvt, cutWeight_flip hJs ht', cutWeight_pin hv hs]
  rw [hw, phase_complement hs hz, hf t hs, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
    Complex.ofReal_mul, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

theorem minusSum_flip (hv : v ∉ s) (hJs : ∀ i j, J i j = J j i)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    minusSum J s v z (fun _ ↦ 1) = (∏ i ∈ s, z i) *
      conj (configSum J s (fun i ↦ z i * (J i v : ℂ)) (fun _ ↦ 1)) := by
  simpa using minusSum_parity hv hJs hz (fun _ ↦ 1) 1 (by simp)

theorem minusSum_spin_flip (hv : v ∉ s) (hJs : ∀ i j, J i j = J j i)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) {o : V} (ho : o ∈ insert v s) :
    minusSum J s v z (spinAt o) = -((∏ i ∈ s, z i) *
      conj (configSum J s (fun i ↦ z i * (J i v : ℂ)) (spinAt o))) := by
  have hf : ∀ t ⊆ s, spinAt o (insert v (s \ t)) = -1 * conj (spinAt o t) := by
    intro t ht
    by_cases h : o ∈ t
    · have hne : o ≠ v := by rintro rfl; exact hv (ht h)
      simp [spinAt, hne, h]
    · have hi : o ∈ insert v (s \ t) := by
        rcases Finset.mem_insert.mp ho with rfl | hos
        · exact Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hos, h⟩)
      simp [spinAt, hi, h]
  simpa using minusSum_parity hv hJs hz (spinAt o) (-1) hf

end Magnetization
