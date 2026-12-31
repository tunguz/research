import Turns.CentralizerBasis

/-! # From local changes of basis to a projective group action

The index set may include fixed indices (the straight and reversal blocks)
and moving indices (the turns). The only input is an implementing matrix
for each group element. No compatibility between the matrices is assumed.

A scalar simultaneous centralizer makes the projective class unique.
With a nonscalar centralizer the simultaneous normal forms give a stronger
result. The implementers can be chosen to form an ordinary representation,
even when the common basis is triangular and the blocks have Jordan parts.
-/

noncomputable section

namespace Turns.Centralizer

open Matrix
open scoped MatrixGroups

variable {G ι : Type*} [Group G] [MulAction G ι]

/-- One change of basis works simultaneously on the entire family. -/
def Implements (B : ι → Mat) (g : G) (R : GL₂) : Prop :=
  ∀ i, (R : Mat) * B i = B (g • i) * (R : Mat)

variable {B : ι → Mat} {g h : G} {R S : GL₂}

theorem Implements.conj (hr : Implements B g R) (i : ι) :
    (R : Mat) * B i * ↑R⁻¹ = B (g • i) := by
  rw [hr i, Units.mul_inv_cancel_right]

theorem Implements.trace (hr : Implements B g R) (i : ι) :
    (B (g • i)).trace = (B i).trace := by
  rw [← hr.conj i, trace_units_conj]

theorem Implements.mul (hr : Implements B g R) (hs : Implements B h S) :
    Implements B (g * h) (R * S) := by
  intro i
  rw [Units.val_mul, mul_assoc, hs i, ← mul_assoc, hr (h • i), mul_assoc, mul_smul]

/-- In the scalar-centralizer case, the projective class of a lift is forced. -/
theorem projective_unique
    (hc : ∀ X : Mat, (∀ i, X * B i = B i * X) → X ∈ Set.range (scalar (Fin 2)))
    (hr : Implements B g R) (hs : Implements B g S) :
    ProjGenLinGroup.mk R = ProjGenLinGroup.mk S := by
  refine ProjGenLinGroup.mk_eq_mk_iff'.mpr ⟨R⁻¹ * S, ?_, mul_inv_cancel_left _ _⟩
  apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  apply hc
  intro i
  have he : (↑R⁻¹ : Mat) * B (g • i) = B i * ↑R⁻¹ := by
    rw [← hr.conj i, ← mul_assoc, Units.inv_mul_cancel_left]
  rw [Units.val_mul, mul_assoc, hs i, ← mul_assoc, he, mul_assoc]

/-- A projective class acts by conjugation independently of the representative. -/
theorem Implements.of_mk_eq (hr : Implements B g R)
    (he : ProjGenLinGroup.mk R = ProjGenLinGroup.mk S) :
    Implements B g S := by
  obtain ⟨Z, hz, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff'.mp he
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
  intro i
  rw [Units.val_mul, ← ha, mul_assoc, scalar_comm _ (Commute.all _), ← mul_assoc,
    hr i, mul_assoc]

private theorem implements_inBasis (P : GL₂) (hr : Implements B g R) :
    Implements (fun i => inBasis P (B i)) g (P⁻¹ * R * P) := by
  intro i
  simp only [inBasis, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc (R : Mat), hr i, mul_assoc]

private theorem linear_in_original_basis (P : GL₂)
    (hl : ∃ σ : G →* GL₂, ∀ g, Implements (fun i => inBasis P (B i)) g (σ g)) :
    ∃ ρ : G →* GL₂, ∀ g, Implements B g (ρ g) := by
  obtain ⟨σ, hs⟩ := hl
  refine ⟨(MulAut.conj P).toMonoidHom.comp σ, fun g => ?_⟩
  have h' := implements_inBasis P⁻¹ (hs g)
  change Implements B g (P * σ g * P⁻¹)
  simpa only [inBasis, inv_inv, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
    mul_one] using h'

/-- If implementers are unique within a multiplicatively closed set of
normal forms, multiplication there automatically gives a representation. -/
private theorem linear_of_unique (C : GL₂ → Prop)
    (hmul : ∀ R S, C R → C S → C (R * S))
    (hex : ∀ g : G, ∃ R, C R ∧ Implements B g R)
    (hu : ∀ (g : G) R S, C R → C S → Implements B g R → Implements B g S → R = S) :
    ∃ ρ : G →* GL₂, ∀ g, Implements B g (ρ g) := by
  choose R hC hR using hex
  exact ⟨MonoidHom.mk' R (fun g h => hu _ _ _ (hC _) (hmul _ _ (hC g) (hC h))
    (hR _) ((hR g).mul (hR h))), hR⟩

private theorem linear_of_invariant (hinv : ∀ (g : G) i, B (g • i) = B i) :
    ∃ ρ : G →* GL₂, ∀ g, Implements B g (ρ g) := by
  refine ⟨1, fun g i => ?_⟩
  simp [hinv]

/-- The nontrivial permutation of the two diagonal entries. -/
def exchange : GL₂ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0]
  (by simp [det_fin_two])

private theorem exchange_sq : exchange * exchange = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchange, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_D (a b : ℂ) :
    (exchange : Mat) * D a b = D b a * (exchange : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchange, D, Matrix.mul_apply, Fin.sum_univ_two]

variable (x y : ι → ℂ)

private theorem permutes_D (hr : Implements (fun i => D (x i) (y i)) g R) :
    (∀ i, x (g • i) = x i ∧ y (g • i) = y i) ∨
    (∀ i, x (g • i) = y i ∧ y (g • i) = x i) := by
  have ht (i : ι) : x (g • i) + y (g • i) = x i + y i := by
    simpa [D, trace_fin_two] using hr.trace i
  by_cases h : (R : Mat) 0 0 = 0
  · have h' : (R : Mat) 0 1 ≠ 0 := by
      intro h'
      exact GeneralLinearGroup.det_ne_zero R (by simp [det_fin_two, h, h'])
    right
    intro i
    have hx : x (g • i) = y i := by
      apply mul_right_cancel₀ h'
      rw [mul_comm (y i)]
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Mat => M 0 1) (hr i).symm
    refine ⟨hx, ?_⟩
    have he := ht i
    rwa [hx, add_comm (x i), add_right_inj] at he
  · left
    intro i
    have hx : x (g • i) = x i := by
      apply mul_right_cancel₀ h
      rw [mul_comm (x i)]
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Mat => M 0 0) (hr i).symm
    refine ⟨hx, ?_⟩
    have he := ht i
    rwa [hx, add_right_inj] at he

/-- In a common diagonal basis, permutation matrices suffice. -/
theorem diagonal_linear
    (hlocal : ∀ g : G, ∃ R, Implements (fun i => D (x i) (y i)) g R) :
    ∃ ρ : G →* GL₂, ∀ g, Implements (fun i => D (x i) (y i)) g (ρ g) := by
  by_cases h : ∀ i, x i = y i
  · apply linear_of_invariant
    intro g i
    obtain ⟨R, hR⟩ := hlocal g
    rcases permutes_D x y hR with hd | hd <;> simp [(hd i).1, (hd i).2, h]
  push Not at h
  obtain ⟨k, hk⟩ := h
  apply linear_of_unique (fun R => R = 1 ∨ R = exchange)
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [exchange_sq]
  · intro g
    obtain ⟨R, hR⟩ := hlocal g
    rcases permutes_D x y hR with hd | hd
    · exact ⟨1, Or.inl rfl, fun i => by simp [(hd i).1, (hd i).2]⟩
    · exact ⟨exchange, Or.inr rfl, fun i => by
        simp only [(hd i).1, (hd i).2, exchange_D]⟩
  · intro g R S hR hS hr hs
    have hdiff : Implements (fun i => D (x i) (y i)) g 1 →
        Implements (fun i => D (x i) (y i)) g exchange → False := by
      intro h1 he
      have hA : D (x k) (y k) = D (x (g • k)) (y (g • k)) := by simpa using h1 k
      have he' := he k
      simp only [← hA] at he'
      apply hk
      simpa [exchange, D, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Mat => M 1 0) he'
    rcases hR with rfl | rfl <;> rcases hS with rfl | rfl
    · rfl
    · exact (hdiff hr hs).elim
    · exact (hdiff hs hr).elim
    · rfl

/-- Equal diagonal entries of a Jordan family are constant on each orbit. -/
theorem jordan_invariant (hr : Implements (fun i => J (x i) (y i)) g R) (i : ι) :
    x (g • i) = x i := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  simpa [two_mul, J, trace_fin_two] using hr.trace i

/-- A single nonzero Jordan entry forces every implementing matrix to
preserve the common eigenline. Its diagonal ratio scales every Jordan entry. -/
private theorem jordan_scaling {k : ι} (hk : y k ≠ 0)
    (hr : Implements (fun i => J (x i) (y i)) g R) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, c * y i = y (g • i) := by
  have hx := jordan_invariant x y hr
  have hl : (R : Mat) 1 0 = 0 := by
    have he := congrArg (fun M : Mat => M 1 1) (hr k)
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, hx, mul_comm (x k)] at he
    exact he.resolve_right hk
  have hdet := GeneralLinearGroup.det_ne_zero R
  rw [det_fin_two, hl, mul_zero, sub_zero] at hdet
  obtain ⟨ha, hd⟩ := mul_ne_zero_iff.mp hdet
  refine ⟨(R : Mat) 0 0 / (R : Mat) 1 1, div_ne_zero ha hd, fun i => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  have he := congrArg (fun M : Mat => M 0 1) (hr i)
  simp only [J, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, hx] at he
  rwa [mul_comm (x i), add_comm ((R : Mat) 0 0 * y i), add_right_inj] at he

/-- In the triangular case the implementing matrices may be chosen diagonal,
even if the blocks themselves are not diagonalizable. -/
theorem jordan_linear
    (hlocal : ∀ g : G, ∃ R, Implements (fun i => J (x i) (y i)) g R) :
    ∃ ρ : G →* GL₂, ∀ g, Implements (fun i => J (x i) (y i)) g (ρ g) := by
  by_cases h : ∀ i, y i = 0
  · apply linear_of_invariant
    intro g i
    obtain ⟨R, hr⟩ := hlocal g
    simp [jordan_invariant x y hr, h]
  push Not at h
  obtain ⟨k, hk⟩ := h
  apply linear_of_unique (fun R => ∃ a, (R : Mat) = D a 1)
  · rintro R S ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [Units.val_mul, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  · intro g
    obtain ⟨R, hr⟩ := hlocal g
    obtain ⟨a, ha, hscale⟩ := jordan_scaling x y hk hr
    have hd : (D a 1).det ≠ 0 := by simpa [D, det_fin_two] using ha
    refine ⟨GeneralLinearGroup.mkOfDetNeZero (D a 1) hd, ⟨a, rfl⟩, fun i => ?_⟩
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [D, J, Matrix.mul_apply, Fin.sum_univ_two, jordan_invariant x y hr,
        hscale, mul_comm (x i)]
  · rintro g R S ⟨a, ha⟩ ⟨b, hb⟩ hr hs
    have hscale (T : GL₂) (c : ℂ) (ht : (T : Mat) = D c 1)
        (ht' : Implements (fun i => J (x i) (y i)) g T) : c * y k = y (g • k) := by
      simpa [ht, D, J, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Mat => M 0 1) (ht' k)
    have hab : a = b := mul_right_cancel₀ hk
      ((hscale R a ha hr).trans (hscale S b hb hs).symm)
    exact Units.ext (by rw [ha, hb, hab])

/-- With a nonscalar simultaneous centralizer the action can be implemented
by an ordinary representation. -/
theorem linear_of_nonscalar
    (hc : ∃ X : Mat, X ∉ Set.range (scalar (Fin 2)) ∧ ∀ i, X * B i = B i * X)
    (hlocal : ∀ g : G, ∃ R, Implements B g R) :
    ∃ ρ : G →* GL₂, ∀ g, Implements B g (ρ g) := by
  obtain ⟨P, hP⟩ := simultaneous_normal_form hc
  apply linear_in_original_basis P
  have ht : ∀ g : G, ∃ R, Implements (fun i => inBasis P (B i)) g R := by
    intro g
    obtain ⟨R, hr⟩ := hlocal g
    exact ⟨_, implements_inBasis P hr⟩
  rcases hP with hd | hj
  · choose a b h using hd
    simp only [h] at ht ⊢
    exact diagonal_linear a b ht
  · choose a b h using hj
    simp only [h] at ht ⊢
    exact jordan_linear a b ht

/-- Local implementability on two internal states implies the existence
of a projective action implementing the whole family. Every representative
of each projective class implements the corresponding group element. -/
theorem projective_action (hlocal : ∀ g : G, ∃ R, Implements B g R) :
    ∃ ρ : G →* PGL(2, ℂ), ∀ (g : G) (R : GL₂),
      ProjGenLinGroup.mk R = ρ g → Implements B g R := by
  by_cases hc : ∀ X : Mat, (∀ i, X * B i = B i * X) → X ∈ Set.range (scalar (Fin 2))
  · choose R hR using hlocal
    have hm (g h : G) : ProjGenLinGroup.mk (R (g * h)) =
        ProjGenLinGroup.mk (R g) * ProjGenLinGroup.mk (R h) := by
      rw [← map_mul]
      exact projective_unique hc (hR _) ((hR g).mul (hR h))
    exact ⟨MonoidHom.mk' (fun g => ProjGenLinGroup.mk (R g)) hm,
      fun g _ he => (hR g).of_mk_eq he.symm⟩
  · push Not at hc
    obtain ⟨X, hx, hns⟩ := hc
    obtain ⟨σ, hs⟩ := linear_of_nonscalar ⟨X, hns, hx⟩ hlocal
    exact ⟨ProjGenLinGroup.mk.comp σ, fun g _ he => (hs g).of_mk_eq he.symm⟩

end Turns.Centralizer
