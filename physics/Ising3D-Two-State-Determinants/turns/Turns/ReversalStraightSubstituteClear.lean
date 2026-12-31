import Turns.ReversalStraightMark

/-! # Uniformly clearing the Laurent powers of x in a marked truncation

The finite marked polynomial has coefficients that are Laurent polynomials.
All may be cleared with one common power. Coefficientwise contractions
such as taking constant phases preserve all marking inequalities.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open scoped LaurentPolynomial Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def project (φ : R → S) (hφ : φ 0 = 0) (f : Rep R) : Rep S :=
  AddMonoidAlgebra.ofCoeff (f.coeff.mapRange φ hφ)

theorem project_coeff (φ : R → S) (hφ : φ 0 = 0) (f : Rep R) (d : Deg) :
    (project φ hφ f).coeff d = φ (f.coeff d) := Finsupp.mapRange_apply (hf:=hφ)

theorem Good.project {f : Rep R} {c : ℤ} {m : Finset (Fin 3)}
    (h : Good m c f) (φ : R → S) (hφ : φ 0 = 0) : Good m c (Mark.project φ hφ f) := by
  have hn (d : Deg) (hd : (Mark.project φ hφ f).coeff d ≠ 0) : f.coeff d ≠ 0 := by
    intro hz
    exact hd (by rw [project_coeff,hz,hφ])
  exact ⟨fun d hd => h.bound d (hn d hd),fun d hd => h.lead d (hn d hd)⟩

def shift (f : Rep R[T;T⁻¹]) : ℕ :=
  f.coeff.support.sup (fun d => (f.coeff d).exists_T_pow.choose)

def clearAt (m : ℕ) (P : R[T;T⁻¹]) := LaurentPolynomial.trunc (P*LaurentPolynomial.T (m:ℤ))

theorem clearAt_zero (m : ℕ) : clearAt m (0:R[T;T⁻¹]) = 0 := by simp [clearAt]

def clear (f : Rep R[T;T⁻¹]) : Rep R[X] :=
  project (clearAt (shift f)) (clearAt_zero _) f

theorem Good.clear {f : Rep R[T;T⁻¹]} {c : ℤ} {m : Finset (Fin 3)}
    (h : Good m c f) : Good m c (Mark.clear f) :=
  h.project _ (clearAt_zero _)

theorem clearAt_eq {m : ℕ} {P : R[T;T⁻¹]} (h : P.exists_T_pow.choose ≤ m) :
    (clearAt m P).toLaurent = P*LaurentPolynomial.T (m:ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨Q,hQ⟩ := P.exists_T_pow.choose_spec
  have hx : (Polynomial.X^k : R[X]).toLaurent = LaurentPolynomial.T (k:ℤ) := by
    rw [map_pow,Polynomial.toLaurent_X,LaurentPolynomial.T_pow,mul_one]
  rw [clearAt,Nat.cast_add,LaurentPolynomial.T_add,← mul_assoc,←hQ,←hx,
    ←map_mul,Polynomial.trunc_toLaurent]

theorem clear_coeff (f : Rep R[T;T⁻¹]) (d : Deg) :
    ((clear f).coeff d).toLaurent = f.coeff d * LaurentPolynomial.T (shift f:ℤ) := by
  rw [clear,project_coeff]
  by_cases hd : f.coeff d = 0
  · rw [hd,clearAt_zero,map_zero,zero_mul]
  exact clearAt_eq (Finset.le_sup (f:=fun t : Deg => (f.coeff t).exists_T_pow.choose)
    (Finsupp.mem_support_iff.mpr hd))

theorem clear_support (f : Rep R[T;T⁻¹]) :
    (clear f).coeff.support = f.coeff.support := by
  ext d
  simp only [Finsupp.mem_support_iff, ne_eq]
  rw [← Polynomial.toLaurent_injective.eq_iff (a:=(clear f).coeff d) (b:=0),
    clear_coeff,map_zero,(LaurentPolynomial.isUnit_T _).mul_left_eq_zero]

end Turns.Reversal.Straight.Mark
