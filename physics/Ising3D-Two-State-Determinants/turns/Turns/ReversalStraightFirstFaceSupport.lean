import Turns.ReversalStraightFirstFaceMap
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Phase and parameter support of the actual Taylor rows -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Turns.Projection Taylor
open scoped Polynomial

variable {K : Type*} [NormedField K] [CharZero K]

def slot (K : Type*) [NormedField K] [CharZero K] (d : Exp) (i : Mixed.Degree) (m : ℕ) :=
  pick (Finsupp.equivFunOnFinite.symm d)
    (C (Taylor.select i * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K i m)

theorem mass_eq (d : Exp) :
    mass d = d 0 + d 1 + d 2 + d 4 + d 5 := by
  simp [mass,Fin.sum_univ_succ]; omega

theorem face_invariant (w : Fin 6 → K) (hw : w 0 = 1) (hw₁ : w 1 = 1)
    (hw₃ : w 3 = 1) (hw₄ : w 4 = 1) (i : Mixed.Degree) (m : ℕ) (n : ℕ) :
    mark w (coeff n (Taylor.face K i m)) = coeff n (Taylor.face K i m) := by
  rw [← coeff_map,Taylor.face,row_map]
  simp only [mark_X,hw,hw₁,hw₃,hw₄,map_one,one_mul]

theorem face_degree (j : Fin 6) (hj : j = 2 ∨ j = 5)
    (i : Mixed.Degree) (m n : ℕ) :
    MvPolynomial.degreeOf j (coeff n (Taylor.face K i m)) ≤ 0 := by
  let w : Fin 6 → K := fun k => if k = j then 0 else 1
  have he := face_invariant w (by rcases hj with rfl|rfl <;> simp [w])
    (by rcases hj with rfl|rfl <;> simp [w]) (by rcases hj with rfl|rfl <;> simp [w])
    (by rcases hj with rfl|rfl <;> simp [w]) i m n
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  by_contra h
  have hz : ∏ k, w k ^ d k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w,zero_pow (show d j ≠ 0 by omega)])
  apply MvPolynomial.mem_support_iff.mp hd
  rw [← he,coeff_mark,hz,zero_mul]

omit [CharZero K] in
theorem select_degree (j : Fin 6) (hj : j = 2 ∨ j = 5) (i : Mixed.Degree) :
    MvPolynomial.degreeOf j (Taylor.select i : Vars K) ≤
      if j = 2 then i.2.2 else i.2.1 := by
  have hx : MvPolynomial.degreeOf j (MvPolynomial.X 2 - 2*MvPolynomial.X 4 : Vars K) ≤
      if j = 2 then 1 else 0 := by
    have he : (MvPolynomial.X 2 - 2*MvPolynomial.X 4 : Vars K) =
        MvPolynomial.X 2 + MvPolynomial.C (-2)*MvPolynomial.X 4 := by
      rw [map_neg,map_ofNat]; ring
    rw [he]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · exact le_of_eq (MvPolynomial.degreeOf_X _ _)
    · refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
      rcases hj with rfl|rfl <;> simp [MvPolynomial.degreeOf_X]
  rw [Taylor.select]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans
    ((Nat.add_le_add (MvPolynomial.degreeOf_pow_le _ _ _)
    ((MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hx))).trans ?_)
  rcases hj with rfl|rfl <;> simp [MvPolynomial.degreeOf_X]


theorem slot_degree (j : Fin 6) (hj : j = 2 ∨ j = 5) (d : Exp) (i : Mixed.Degree)
    (m : ℕ) (h : slot K d i m ≠ 0) :
    d j ≤ if j = 2 then i.2.2 else i.2.1 := by
  have hn : ∃ n, coeff n (slot K d i m) ≠ 0 := by
    by_contra! hh; exact h (PowerSeries.ext fun n => by rw [hh,map_zero])
  obtain ⟨n,hn⟩ := hn
  rw [slot,pick_coeff,coeff_C_mul] at hn
  have hd := (MvPolynomial.degreeOf_mul_le j
    (Taylor.select i * MvPolynomial.C ((6:K)⁻¹)) (coeff n (Taylor.face K i m))).trans
      (Nat.add_le_add ((MvPolynomial.degreeOf_mul_C_le _ _ _).trans
        (select_degree (K := K) j hj i)) (face_degree j hj i m n))
  rw [Nat.add_zero,MvPolynomial.degreeOf_le_iff] at hd
  exact hd _ (MvPolynomial.mem_support_iff.mpr hn)

theorem slot_noρ (d : Exp) (i : Mixed.Degree) (m : ℕ)
    (h : slot K d i m ≠ 0) (hz : d 5 = 0) : i.2.1 = 0 := by
  by_contra hi
  let w : Fin 6 → K := fun k => if k = 5 then 0 else 1
  have hw (j : Fin 6) (hj : d j ≠ 0) : w j = 1 :=
    ite_eq_right (fun (he : j = 5) => hj (by rw [he,hz]))
  apply h
  rw [slot,← pick_mark w d hw,map_mul,map_C,Taylor.select,map_mul (mark w),map_mul (mark w),map_pow (mark w),mark_X]
  have h5 : w 5 = 0 := by simp [w]
  rw [h5,map_zero,zero_mul,zero_pow hi,zero_mul,zero_mul,map_zero,zero_mul,map_zero]

theorem vanish_row {R : Type*} [CommRing R] [Algebra ℚ R] (B p E q : R)
    (i : Mixed.Degree) (m : ℕ) (hm : m ≤ 3) (hd : i.1 < m) :
    Mixed.row 1 B p E q m i = 0 := by
  ext1 n
  rw [Mixed.row,Mixed.slice_coeff,Mixed.slice_coeff,Mixed.slice_coeff,Mixed.packed,
    Explicit.eta_order _ _ _ _ _ _ _ _ _ _ _ hm hd,map_zero,map_zero,map_zero]

theorem slot_support (d : Exp) (i : Mixed.Degree) (hi : i ∈ box d)
    (m : ℕ) (hm : m ≤ 3) (h : slot K d i m ≠ 0) :
    m ≤ i.1 ∧ i.1 ≤ d 0 + d 1 + d 4 ∧ d 5 ≤ i.2.1 ∧ d 2 ≤ i.2.2 ∧
    (d 5 = 0 → i.2.1 = 0) := by
  have h₅ : d 5 ≤ i.2.1 := slot_degree 5 (.inr rfl) d i m h
  have h₂ : d 2 ≤ i.2.2 := slot_degree 2 (.inl rfl) d i m h
  rw [mem_box,mass_eq] at hi
  refine ⟨?_,by omega,h₅,h₂,slot_noρ d i m h⟩
  by_contra! hh
  have he : Taylor.face K i m = 0 := by
    rw [Taylor.face]
    exact vanish_row _ _ _ _ (i.1,i.2.2,i.2.1) m hm hh
  exact h (by rw [slot,he,mul_zero,map_zero])

omit [CharZero K] in
theorem pick_poly' (d : Mon) {F : (Vars K)⟦X⟧} (h : Pole.Poly F) :
    Pole.Poly (pick d F) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n, fun j hj => by rw [pick_coeff,hn _ hj]; rfl⟩

theorem regular_slot (d : Exp) (i : Mixed.Degree) : Pole.Poly (slot K d i 0) := by
  obtain ⟨n,p,hp⟩ := Mixed.row_local (1 : Vars K) (MvPolynomial.X 3) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 4) 0 (by decide) (i.1,i.2.2,i.2.1)
  simp only [Pole.D,ite_true,one_pow,Polynomial.coe_one,mul_one] at hp
  rw [slot,Taylor.face,hp]
  exact pick_poly' _ ((Pole.Poly.const _).mul (Pole.Poly.coe _))

end Turns.Reversal.Straight.First.Face

