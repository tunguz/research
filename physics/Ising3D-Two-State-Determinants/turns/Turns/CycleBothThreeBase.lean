import Turns.CycleBothIntegrationBase

/-!
# The straight quadratic and the prime-three filtration

All the arguments use norm inequalities. No discretely valued subfield,
common denominator, or bound on ramification is needed.
-/

noncomputable section
namespace Turns.Reversal.Poles
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [CharZero K] in
private theorem norm_root {u v : K} (ha : ‖u+v‖ ≤ 1) (hd : ‖u*v‖ ≤ 1) : ‖u‖ ≤ 1 := by
  by_contra! hu
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_mul] at hd
    exact (le_mul_of_one_le_left (norm_nonneg _) hu.le).trans hd
  have hm := (norm_add_le_max (u+v) (-v)).trans (max_le ha (by rwa [norm_neg]))
  rw [add_neg_cancel_right] at hm
  exact hu.not_ge hm

/-- Both roots of a monic integral quadratic remain in the norm ball,
including the repeated-root case. -/
theorem integral_quadratic [IsAlgClosed K] (a d : integers K) :
    ∃ u v : integers K, a = u+v ∧ d = u*v := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((a : K)^2 - 4*(d : K)) (by decide : 0 < 2)
  let u := ((a : K)+t)/2
  let v := ((a : K)-t)/2
  have ha : (a : K) = u+v := by dsimp [u,v]; ring
  have hd : (d : K) = u*v := by
    dsimp [u,v]
    linear_combination ht / 4
  have ha' : ‖u+v‖ ≤ 1 := ha ▸ (show ‖(a : K)‖ ≤ 1 from a.property)
  have hd' : ‖u*v‖ ≤ 1 := hd ▸ (show ‖(d : K)‖ ≤ 1 from d.property)
  have hu := norm_root ha' hd'
  have hv : ‖v‖ ≤ 1 := norm_root (v := u) (by rwa [add_comm]) (by rwa [mul_comm])
  exact ⟨⟨u,hu⟩, ⟨v,hv⟩, Subtype.ext ha, Subtype.ext hd⟩

theorem unit_roots [IsAlgClosed K] (a d : integers K) (hd : residue d ≠ 0) :
    ∃ u v : integers K, a = u+v ∧ d = u*v ∧ IsUnit u ∧ IsUnit v := by
  obtain ⟨u,v,ha,h⟩ := integral_quadratic a d
  have hunit : IsUnit d :=
    (unit_iff_norm_one d).mpr (le_antisymm d.property (not_lt.mp (mt (valnorm_lt d).mpr hd)))
  rw [h, IsUnit.mul_iff] at hunit
  exact ⟨u,v,ha,h,hunit⟩

theorem residue_radical (x : integers K) (hx : residue x = 0) :
    x ∈ (Ideal.span {(3 : integers K)}).radical := by
  have h3 : (integers K).subtype 3 ≠ 0 := by rw [map_ofNat]; norm_num
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h3) ((valnorm_lt x).mp hx)
  refine Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr (integral_dvd h3 ?_)⟩
  rw [map_pow, norm_pow]
  exact hn.le

omit [CharZero K] in
theorem three_hausdorff (h3 : ‖(3 : K)‖ < 1) :
    IsHausdorff (Ideal.span {(3 : integers K)}) (integers K) := by
  apply isHausdorff_iff.mpr
  intro x hx
  by_contra h
  have hx' : (integers K).subtype x ≠ 0 := fun he => h (Subtype.ext he)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx') h3
  have he : Ideal.Quotient.mk (Ideal.span {(3 : integers K)} ^ n) x =
      Ideal.Quotient.mk (Ideal.span {(3 : integers K)} ^ n) 0 := by
    simpa using! hx n
  rw [Ideal.Quotient.eq, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at he
  obtain ⟨y,hy⟩ := he
  apply hn.not_ge
  rw [hy, map_mul, map_pow, map_ofNat, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) y.property

end Turns.Reversal.Poles
