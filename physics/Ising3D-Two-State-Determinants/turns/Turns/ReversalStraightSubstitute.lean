import Turns.ReversalStraightInfinity
import Turns.ReversalStraightScale
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Finiteness of each coefficient under the second straight substitution

Once the power of ρ paying for Yⁿ is removed, the leftover powers of ρ,
B and q bound the entire original exponent vector. Thus each coefficient
is a finite sum, including in arbitrarily highly ramified fields.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Substitute
open MvPolynomial IsUltrametricDist First

variable {K : Type*} [NormedField K]

abbrev Poly (K : Type*) [NormedField K] := MvPolynomial (Fin 6) K

def bounded (f : Poly K) := ∀ a, ‖f.coeff a‖ ≤ 1

theorem bounded.const {v : K} (hv : ‖v‖ ≤ 1) : bounded (C v) := by
  intro a
  rw [coeff_C]
  split <;> simp [hv]

theorem bounded.var (i : Fin 6) : bounded (X i : Poly K) := by
  intro a
  rw [coeff_X]
  split <;> simp

variable [IsUltrametricDist K] {p q : Poly K}

theorem bounded.mul (hp : bounded p) (hq : bounded q) : bounded (p*q) := by
  intro a
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro b _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hq _)).trans (hp _)

theorem bounded.pow (hp : bounded p) (m : ℕ) : bounded (p^m) := by
  induction m with
  | zero =>
    rw [pow_zero,← map_one C]
    exact bounded.const (by simp)
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem bounded.sub (hp : bounded p) (hq : bounded q) : bounded (p-q) := by
  intro a
  change ‖p.coeff a - q.coeff a‖ ≤ 1
  exact (norm_sub_max _ _).trans (max_le (hp _) (hq _))

theorem bounded.add (hp : bounded p) (hq : bounded q) : bounded (p+q) := by
  intro a
  change ‖p.coeff a + q.coeff a‖ ≤ 1
  exact (norm_add_le_max _ _).trans (max_le (hp _) (hq _))

variable {n : ℕ} {a : Exp → K}

/-- The four factors containing ρ have had a total of main d powers
of ρ extracted. The term is used only if n ≤ main d. -/
def term (a : Exp → K) (n : ℕ) (d : Exp) : Poly K :=
  X 5^(main d-n) * (X 3^d 3 * (X 4^d 4 *
    (C (a d) * X 1^d 1 *
      (C (2:K)⁻¹*(X 0-C 8*X 5*X 1))^d 0 *
      (X 2-C 2*X 3+C 4*X 5*X 1)^d 2)))

theorem term_bounded (h₃ : ‖(3:K)‖ < 1) (h : Supported n a) (d : Exp) :
    bounded (term a n d) := by
  have hn (i : ℕ) := bounded.const (norm_natCast_le_one K i)
  have h₂ : bounded (C (2:K) : Poly K) := by simpa using hn 2
  have h₄ : bounded (C (4:K) : Poly K) := by simpa using hn 4
  have h₈ : bounded (C (8:K) : Poly K) := by simpa using hn 8
  have ht : bounded (C ((2:K)⁻¹) : Poly K) :=
    bounded.const (by rw [norm_inv,Leading.norm_two h₃,inv_one])
  have hd : bounded (C (a d) : Poly K) := by
    apply bounded.const
    by_cases he : a d = 0
    · simp [he]
    exact (h d he).2
  have Xb := bounded.var (K:=K)
  exact ((Xb 5).pow _).mul (((Xb 3).pow _).mul (((Xb 4).pow _).mul
    (((hd.mul ((Xb 1).pow _)).mul
      ((ht.mul ((Xb 0).sub ((h₈.mul (Xb 5)).mul (Xb 1)))).pow _)).mul
      ((((Xb 2).sub (h₂.mul (Xb 3))).add ((h₄.mul (Xb 5)).mul (Xb 1))).pow _))))

omit [IsUltrametricDist K] in
private theorem lower_X {i : Fin 6} {r : ℕ} {m : Fin 6 →₀ ℕ}
    (hn : (X i^r*p).coeff m ≠ 0) :
    r ≤ m i ∧ ∃ b : Fin 6 →₀ ℕ, b ≤ m ∧ p.coeff b ≠ 0 := by
  rw [coeff_mul] at hn
  obtain ⟨⟨u,v⟩,huv,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  change u+v=m at huv
  subst m
  rw [X_pow_eq_monomial,coeff_monomial] at h
  simp only [ite_mul,one_mul,zero_mul,ne_eq] at h
  split at h
  · rename_i hu
    subst u
    refine ⟨?_,v,le_add_self,h⟩
    simp
  · contradiction

def bound (n : ℕ) (b : Exp) : Finset Exp :=
  Finset.Iic (fun _ : Fin 6 => n+b 5+b 3+b 4)

def coeffAt (f : Poly K) (b : Exp) := f.coeff (Finsupp.equivFunOnFinite.symm b)

omit [IsUltrametricDist K] in
theorem term_support {d b : Exp} (hn : coeffAt (term a n d) b ≠ 0) :
    d ∈ bound n b := by
  obtain ⟨h₅,u,hu,hn⟩ := lower_X hn
  obtain ⟨h₃,v,hv,hn⟩ := lower_X hn
  obtain ⟨h₄,_⟩ := lower_X hn
  have h3 := h₃.trans (hu 3)
  have h4 := h₄.trans ((hv 4).trans (hu 4))
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply,main] at h₅ h3 h4
  rw [bound,Finset.mem_Iic]
  intro i
  fin_cases i <;> simp <;> omega

def rowCoeff (a : Exp → K) (n : ℕ) (b : Exp) :=
  ∑ d ∈ bound n b, coeffAt (term a n d) b

theorem rowCoeff_le (h₃ : ‖(3:K)‖ < 1) (h : Supported n a) (b : Exp) :
    ‖rowCoeff a n b‖ ≤ 1 :=
  norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun d _ => term_bounded h₃ h d _)

variable {x : Point K}

omit [IsUltrametricDist K] in
theorem term_eval [CharZero K] (h : Supported n a) (hr : x 5 ≠ 0) (d : Exp) :
    eval (nextScale x) (term a n d) = scaled x (x 5) n a d := by
  by_cases hd : a d = 0
  · simp [scaled,term,hd]
  have hm := (h d hd).1
  have he : nextScale x 1 = x 1/x 5 := rfl
  have hp : (2:K)⁻¹ * (nextScale x 0 - 8 * nextScale x 5 * nextScale x 1) = x 0 / x 5 := by
    change (2:K)⁻¹ * (2*x 0/x 5+8*x 1-8*x 5*(x 1/x 5)) = _
    field_simp
    ring
  have hl : nextScale x 2-2*nextScale x 3 + 4*nextScale x 5*nextScale x 1 = x 2 / x 5 := by
    change x 2/x 5+2*x 3-4*x 1-2*x 3+4*x 5*(x 1/x 5) = _
    field_simp
    ring
  simp only [term,map_pow,map_mul,eval_X,map_sub,map_add,eval_C]
  rw [hp,hl,he,scaled,mono]
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change x 5 ^ (main d - n) * (x 3^d 3 * (x 4^d 4 *
    (a d * (x 1/x 5)^d 1 * (x 0/x 5)^d 0 * (x 2/x 5)^d 2))) =
    x 0^d 0 * (x 1^d 1 *(x 2^d 2 *(x 3^d 3 *(x 4^d 4 *x 5^d 5)))) * a d / x 5^n
  have hi : x 5^(main d-n) = x 5^main d/x 5^n :=
    (eq_div_iff (pow_ne_zero n hr)).mpr (by rw [←pow_add,Nat.sub_add_cancel hm])
  rw [hi,main]
  simp only [pow_add,div_pow]
  field_simp

omit [IsUltrametricDist K] in
theorem eval_sum (p : Poly K) (z : Point K) :
    HasSum (fun b : Exp => mono z b * coeffAt p b) (eval z p) := by
  rw [eval_eq']
  let f := (Finsupp.equivFunOnFinite (α:=Fin 6) (M:=ℕ)).toEmbedding
  have h : HasSum (fun b : Exp => mono z b * coeffAt p b)
      (∑ b ∈ p.support.map f, mono z b * coeffAt p b) := by
    apply hasSum_sum_of_ne_finset_zero
    intro b hb
    rw [coeffAt,show p.coeff _ = 0 by
      by_contra hh
      apply hb
      exact Finset.mem_map.mpr ⟨_,mem_support_iff.mpr hh,Finsupp.equivFunOnFinite.apply_symm_apply b⟩,
        mul_zero]
  rw [Finset.sum_map] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro b _
  rw [coeffAt,mono]
  change _ = (∏ i, z i^b i)*p.coeff (Finsupp.equivFunOnFinite.symm
    (Finsupp.equivFunOnFinite b))
  rw [Equiv.symm_apply_apply,mul_comm]

omit [IsUltrametricDist K] in
theorem collected (a : Exp → K) (n : ℕ) (b : Exp) (z : Point K) :
    HasSum (fun d => mono z b * coeffAt (term a n d) b)
      (mono z b * rowCoeff a n b) := by
  rw [rowCoeff,Finset.mul_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro d hd
  rw [show coeffAt (term a n d) b = 0 by by_contra hne; exact hd (term_support hne),mul_zero]

end Turns.Reversal.Straight.Infinity.Substitute
