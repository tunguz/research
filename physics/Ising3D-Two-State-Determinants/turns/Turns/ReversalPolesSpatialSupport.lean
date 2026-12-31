import Turns.ReversalStraightMarkRows

/-!
# Separation of active phase variables and inactive Laurent variables

The two restrictions are additive in the exponent tuple. Working in
nested subrings keeps them valid throughout the finite determinant and
logarithm calculations, even if distinct terms have the same support.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Mark Tensor Mark.Projection
open scoped LaurentPolynomial

namespace AxisSupport

variable {R A : Type*} [CommRing R] [AddCommMonoid A]

def restricted (S : Subring R) (T : AddSubmonoid A) : Subring (AddMonoidAlgebra R A) where
  carrier := {f | (∀ a, f.coeff a ∈ S) ∧ ∀ a, f.coeff a ≠ 0 → a ∈ T}
  one_mem' := by
    classical
    change (∀ a, (AddMonoidAlgebra.single 0 (1:R)).coeff a ∈ S) ∧
      ∀ a, (AddMonoidAlgebra.single 0 (1:R)).coeff a ≠ 0 → a ∈ T
    constructor
    · intro a
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
      split
      · exact S.one_mem
      · exact S.zero_mem
    · intro a ha
      by_cases h : (0:A) = a
      · exact h ▸ T.zero_mem
      exact False.elim (ha (by simp [h]))
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro a
      simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using S.add_mem (hf a) (hg a)
    · intro a ha
      by_cases h : f.coeff a = 0
      · exact hg' a (fun hz => ha (by simp [h,hz]))
      exact hf' a h
  neg_mem' := by
    rintro f ⟨hf,hf'⟩
    constructor
    · intro a
      simpa using S.neg_mem (hf a)
    · intro a ha
      exact hf' a (fun h => ha (by simp [h]))
  mul_mem' := by
    classical
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro a
      rw [AddMonoidAlgebra.coeff_mul]
      unfold Finsupp.sum
      refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
      dsimp only
      split
      · exact S.mul_mem (hf i) (hg j)
      · exact S.zero_mem
    · intro a ha
      by_contra hh
      apply ha
      rw [AddMonoidAlgebra.coeff_mul]
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have h : i+j ≠ a := by
        rintro rfl
        exact hh (T.add_mem (hf' i (Finsupp.mem_support_iff.mp hi))
          (hg' j (Finsupp.mem_support_iff.mp hj)))
      exact ite_eq_right h

theorem single {S : Subring R} {T : AddSubmonoid A} {r : R} {a : A}
    (hr : r ∈ S) (ha : a ∈ T) : AddMonoidAlgebra.single a r ∈ restricted S T := by
  classical
  constructor
  · intro b
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · exact hr
    · exact S.zero_mem
  · intro b hb
    by_cases h : a = b
    · exact h ▸ ha
    exact False.elim (hb (by simp [h]))

def active (m : ℕ) : AddSubmonoid ProjectionMoments.Exponents where
  carrier := {e | (m < 1 → e.1 = 0) ∧ (m < 2 → e.2.1 = 0) ∧ (m < 3 → e.2.2 = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1,h2,h3⟩ ⟨g1,g2,g3⟩
    exact ⟨fun h => by simp [h1 h,g1 h], fun h => by simp [h2 h,g2 h],
      fun h => by simp [h3 h,g3 h]⟩

def inactive (m : ℕ) : AddSubmonoid Deg where
  carrier := {u | ∀ j : Fin 3, j.val < m → u.2.2 j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj
    simp [ha j hj,hb j hj]

variable {K : Type*} [Field K] {m t N : ℕ}

def inner (K : Type*) [Field K] (m : ℕ) : Subring (Coeff K) :=
  restricted ⊤ (active m)

def allowed (K : Type*) [Field K] (m : ℕ) : Subring (Rep (Coeff K)) :=
  restricted (inner K m) (inactive m)

theorem support {f : Rep (Coeff K)} (hf : f ∈ allowed K m)
    {u : Deg} {e : ProjectionMoments.Exponents} (h : (f.coeff u).coeff e ≠ 0) :
    (∀ j : Fin 3, j.val < m → u.2.2 j = 0) ∧
    (m < 1 → e.1 = 0) ∧ (m < 2 → e.2.1 = 0) ∧ (m < 3 → e.2.2 = 0) :=
  ⟨hf.2 u (fun hz => h (by rw [hz]; simp)), (hf.1 u).2 e h⟩

theorem of_inner {c : Coeff K} (h : c ∈ inner K m) : C c ∈ allowed K m :=
  single h (inactive m).zero_mem

theorem const (a : K[T;T⁻¹]) : C (ProjectionMoments.const a) ∈ allowed K m :=
  of_inner (single (S := (⊤ : Subring K[T;T⁻¹])) (by simp) (active m).zero_mem)

theorem par (i : Fin 6) : param i ∈ allowed K m :=
  single (inner K m).one_mem (T := inactive m) (fun _ _ => rfl)

theorem tau_mem : tau ∈ allowed K m :=
  single (inner K m).one_mem (T := inactive m) (fun _ _ => rfl)

theorem axis_mem (i : Fin 3) (hi : ¬ i.val < m) (a : ℤ) : axis i a ∈ allowed K m := by
  apply single (inner K m).one_mem (T := inactive m)
  intro j hj
  have h : j ≠ i := fun he => hi (he ▸ hj)
  exact Pi.single_eq_of_ne h _

theorem v_mem (i : Fin 3) (hi : i.val < m) :
    ProjectionMoments.V i ∈ inner K m := by
  apply single (S := (⊤ : Subring K[T;T⁻¹])) (T := active m) (by simp)
  change (m < 1 → (ProjectionMoments.axis i).1 = 0) ∧
    (m < 2 → (ProjectionMoments.axis i).2.1 = 0) ∧ (m < 3 → (ProjectionMoments.axis i).2.2 = 0)
  fin_cases i <;> simp [ProjectionMoments.axis] at * <;> omega

theorem w_mem (i : Fin 3) (hi : i.val < m) :
    ProjectionMoments.W i ∈ inner K m := by
  apply single (S := (⊤ : Subring K[T;T⁻¹])) (T := active m) (by simp)
  change (m < 1 → (-ProjectionMoments.axis i).1 = 0) ∧
    (m < 2 → (-ProjectionMoments.axis i).2.1 = 0) ∧ (m < 3 → (-ProjectionMoments.axis i).2.2 = 0)
  fin_cases i <;> simp [ProjectionMoments.axis] at * <;> omega

theorem umem (i : Fin 3) (hi : i.val < m) :
    C ((datum K m t).u i) ∈ allowed K m :=
  of_inner ((inner K m).sum_mem fun _ _ => (inner K m).pow_mem (v_mem i hi) _)

theorem geom {f : Rep (Coeff K)} (h : f ∈ allowed K m) (n : ℕ) :
    geo n f ∈ allowed K m :=
  (allowed K m).sum_mem fun _ _ => (allowed K m).pow_mem h _

theorem ofNat (n : ℕ) : (n : Rep (Coeff K)) ∈ allowed K m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (allowed K m).add_mem ih (allowed K m).one_mem

section Marked
variable (K m t N)

theorem two : (2 : Rep (Coeff K)) ∈ (allowed K m) := ofNat 2
theorem four : (4 : Rep (Coeff K)) ∈ (allowed K m) := ofNat 4
theorem eight : (8 : Rep (Coeff K)) ∈ (allowed K m) := ofNat 8

theorem rho : (datum K m t).state.ρ ∈ (allowed K m) := par 5
theorem aa : (datum K m t).state.a ∈ (allowed K m) := (allowed K m).mul_mem ((allowed K m).pow_mem (par 5) 2) (const _)
theorem es : (datum K m t).state.E ∈ (allowed K m) := (allowed K m).mul_mem (par 5) (par 1)
theorem ps : (datum K m t).state.p ∈ (allowed K m) :=
  (allowed K m).mul_mem ((allowed K m).mul_mem (par 5)
    ((allowed K m).sub_mem (par 0) ((allowed K m).mul_mem (eight K m) (es K m t)))) (const _)
theorem qs : (datum K m t).state.q ∈ (allowed K m) := par 4
theorem bs : (datum K m t).state.B ∈ (allowed K m) := par 3
theorem ell : (datum K m t).state.ℓ ∈ (allowed K m) :=
  (allowed K m).sub_mem ((allowed K m).mul_mem (par 5)
    ((allowed K m).add_mem ((allowed K m).sub_mem (par 2) ((allowed K m).mul_mem (two K m) (par 3)))
      ((allowed K m).mul_mem (four K m) (es K m t)))) ((allowed K m).mul_mem (two K m) (par 4))
theorem ts : (datum K m t).state.T ∈ (allowed K m) := (allowed K m).mul_mem (par 5) (const _)
theorem small_e : (datum K m t).state.e ∈ (allowed K m) := (allowed K m).mul_mem (par 1) (const _)
theorem bigW (i : Fin 3) (hi : ¬i.val < m) : (datum K m t).W i ∈ (allowed K m) :=
  (allowed K m).sub_mem ((allowed K m).add_mem (allowed K m).one_mem (const _)) (axis_mem i hi 1)

theorem site_active (i : Fin 3) : ((datum K m t).site N i).active = decide (i.val < m) := rfl
theorem site_w (i : Fin 3) : ((datum K m t).site N i).w ∈ (allowed K m) := by
  simp only [Data.site,datum,decide_eq_true_eq]
  by_cases hi : i.val < m
  · rw [ite_eq_left hi]
    exact (allowed K m).add_mem (of_inner ((inner K m).sub_mem (inner K m).one_mem (v_mem i hi))) (aa K m t)
  · rw [ite_eq_right hi]
    exact (allowed K m).mul_mem (ts K m t) (bigW K m t i hi)
theorem site_z (i : Fin 3) : ((datum K m t).site N i).z ∈ (allowed K m) := by
  simp only [Data.site,datum,decide_eq_true_eq]
  by_cases hi : i.val < m
  · rw [ite_eq_left hi]
    exact of_inner (w_mem i hi)
  · rw [ite_eq_right hi]
    exact geom ((allowed K m).sub_mem ((allowed K m).mul_mem (ts K m t) (bigW K m t i hi)) (aa K m t)) N
theorem site_u (i : Fin 3) (hi : i.val < m) : ((datum K m t).site N i).u ∈ (allowed K m) := umem i hi
theorem normal (i : Fin 3) : (datum K m t).normal N i ∈ (allowed K m) := by
  simp only [Data.normal, show (datum K m t).active i = decide (i.val < m) from rfl,decide_eq_true_eq]
  split
  · rename_i hi
    exact geom ((allowed K m).mul_mem ((allowed K m).sub_mem ((allowed K m).add_mem (ts K m t) (rho K m t)) (aa K m t))
      (umem i hi)) N
  · exact axis_mem i (by assumption) _

theorem excessK (i : Fin 3) (hi : ¬i.val < m) : (datum K m t).excessK N i ∈ (allowed K m) :=
  (allowed K m).mul_mem ((allowed K m).mul_mem
    ((allowed K m).add_mem
      ((allowed K m).sub_mem ((allowed K m).pow_mem tau_mem 2)
        ((allowed K m).mul_mem ((allowed K m).mul_mem (two K m) ((allowed K m).add_mem (allowed K m).one_mem (const _))) (axis_mem i hi 1)))
      ((allowed K m).pow_mem (axis_mem i hi 1) 2)) (const _)) (site_z K m t N i)

theorem phase_mem (i : Fin 3) : phase ((datum K m t).site N i) ∈ (allowed K m) :=
  (allowed K m).mul_mem ((allowed K m).pow_mem ((allowed K m).sub_mem (site_w K m t N i) (two K m)) 2) (site_z K m t N i)

theorem pE : (datum K m t).state.p + 2*(datum K m t).state.ρ*(datum K m t).state.E ∈
    allowed K m := by
  let S := allowed K m
  exact S.add_mem (ps K m t) (S.mul_mem (S.mul_mem (two K m) (rho K m t)) (es K m t))

theorem qE : (datum K m t).state.q - (datum K m t).state.ρ*(datum K m t).state.E ∈
    allowed K m := by
  let S := allowed K m
  exact S.sub_mem (qs K m t) (S.mul_mem (rho K m t) (es K m t))

theorem hTerm (i : Fin 3) : (datum K m t).hTerm N i ∈ allowed K m := by
  let S := allowed K m
  simp only [Data.hTerm, show (datum K m t).active i = decide (i.val < m) from rfl,
    decide_eq_true_eq]
  apply S.mul_mem _ (normal K m t N i)
  split
  · rename_i hi
    simp only [Tensor.H,site_active,decide_eq_true_eq,ite_eq_left hi]
    exact S.mul_mem
      (S.add_mem (S.sub_mem
        (S.sub_mem (S.add_mem (S.neg_mem (ts K m t)) (site_w K m t N i)) (rho K m t))
        (S.mul_mem (pE K m t) (phase_mem K m t N i)))
        (S.mul_mem (two K m) (ps K m t)))
      (site_u K m t N i hi)
  · rename_i hi
    exact S.add_mem
      (S.add_mem (axis_mem i hi 1) (S.mul_mem (par 0) (const _)))
      (S.mul_mem (S.mul_mem (rho K m t) (pE K m t)) (excessK K m t N i hi))

theorem uTerm (i : Fin 3) : (datum K m t).uTerm N i ∈ allowed K m := by
  let S := allowed K m
  simp only [Data.uTerm, show (datum K m t).active i = decide (i.val < m) from rfl,
    decide_eq_true_eq]
  apply S.mul_mem _ (normal K m t N i)
  split
  · rename_i hi
    simp only [Tensor.U,site_active,decide_eq_true_eq,ite_eq_left hi]
    exact S.mul_mem
      (S.neg_mem (S.sub_mem
        (S.add_mem (S.add_mem (S.mul_mem (bs K m t) (site_w K m t N i)) (ell K m t))
          (S.mul_mem (qE K m t) (phase_mem K m t N i)))
        (S.mul_mem (two K m) (qs K m t))))
      (site_u K m t N i hi)
  · rename_i hi
    exact S.add_mem
      (S.add_mem (S.mul_mem (bs K m t) (S.sub_mem tau_mem (axis_mem i hi 1)))
        (S.mul_mem (par 2) (const _)))
      (S.mul_mem (S.mul_mem (rho K m t) (qE K m t)) (excessK K m t N i hi))

theorem pairTerm (i j : Fin 3) : (datum K m t).pairTerm N i j ∈ allowed K m := by
  let S := allowed K m
  simp only [Data.pairTerm,cross,site_active,decide_eq_true_eq]
  apply S.mul_mem _ (normal K m t N j)
  apply S.mul_mem _ (normal K m t N i)
  apply S.mul_mem (S.mul_mem
    (S.mul_mem (S.pow_mem (S.sub_mem S.one_mem (aa K m t)) 2) (site_z K m t N i))
    (site_z K m t N j))
  have diff := S.pow_mem (S.sub_mem (site_w K m t N i) (site_w K m t N j)) 2
  split_ifs with hi hj hj
  · exact S.neg_mem (S.mul_mem (S.mul_mem (S.mul_mem (es K m t) diff)
      (site_u K m t N i hi)) (site_u K m t N j hj))
  · exact S.mul_mem (S.mul_mem (small_e K m t) diff) (site_u K m t N i hi)
  · exact S.mul_mem (S.mul_mem (small_e K m t) diff) (site_u K m t N j hj)
  · exact S.neg_mem (S.mul_mem (es K m t)
      (S.pow_mem (S.sub_mem (bigW K m t i hi) (bigW K m t j hj)) 2))

theorem determinant : (datum K m t).determinant N ∈ allowed K m := by
  let S := allowed K m
  have h := hTerm K m t N
  have u := uTerm K m t N
  have a := pairTerm K m t N
  rw [Data.determinant,tri]
  apply S.add_mem _ (S.mul_mem (a 2 0) (S.add_mem (h 1) (u 1)))
  apply S.add_mem _ (S.mul_mem (a 1 2) (S.add_mem (h 0) (u 0)))
  apply S.add_mem _ (S.mul_mem (a 0 1) (S.add_mem (h 2) (u 2)))
  apply S.sub_mem _ (S.mul_mem (S.mul_mem (S.mul_mem (two K m) (u 0)) (u 1)) (u 2))
  apply S.sub_mem _ (S.mul_mem (S.mul_mem (h 2) (u 0)) (u 1))
  apply S.sub_mem _ (S.mul_mem (S.mul_mem (h 1) (u 2)) (u 0))
  apply S.sub_mem _ (S.mul_mem (S.mul_mem (h 0) (u 1)) (u 2))
  exact S.mul_mem (S.mul_mem (h 0) (h 1)) (h 2)

theorem raw_mem : raw K m N t ∈ allowed K m := by
  let S := allowed K m
  unfold raw logSum
  apply S.sum_mem
  intro j _
  exact S.mul_mem (const _) (S.pow_mem (S.sub_mem (determinant K m t N) S.one_mem) j)

end Marked
end AxisSupport

theorem raw_support {K : Type*} [Field K] (m N t : ℕ) (u : Mark.Deg)
    (e : ProjectionMoments.Exponents) (h : ((Mark.Projection.raw K m N t).coeff u).coeff e ≠ 0) :
    (∀ j : Fin 3, j.val < m → u.2.2 j = 0) ∧
    (m < 1 → e.1 = 0) ∧ (m < 2 → e.2.1 = 0) ∧ (m < 3 → e.2.2 = 0) :=
  AxisSupport.support (AxisSupport.raw_mem K m t N) h

end Turns.Reversal.Straight.Flux
