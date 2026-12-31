import Turns.ReversalStraightFace
import Turns.ReversalStraightSigned

/-!
# Norm-series transfer to the exposed face

This file uses only coefficient sums in the base field. Neither an
analytic substitution at a pole nor a residue-field logarithm is used.
-/
noncomputable section
namespace Turns.Reversal.Straight

open PowerSeries Poles LaurentNorm Walk

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} (x : RepeatScaled Q K)

theorem actual_odd (g : integers K) {n : ℕ} (hn : ¬2 ∣ n) :
    coeff n (actualNorm x g) = 0 := by
  have h := solves (LogDet.constantCoeff_detSeries
    (symbol (ruleOf (((g:K)/x.s) • x.U) (((g:K)/x.s) • x.V) (((g:K)/x.s) • x.W))))
  change Solves (actualTensor x g) (actualNorm x g) at h
  have he : rescale (-1 : K) (V (actualTensor x g)) = V (actualTensor x g) := by
    ext m
    rw [coeff_rescale,actual_derivative]
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' m
    · rw [pow_mul]; norm_num
    · have hz : Pressure.z (2*i+1) = 0 := by
        apply Int.cast_injective (α := ℚ)
        simp [Pressure.z_cast,Pressure.coeff_odd]
      simp [hz]
  have ha : actualNorm x g = rescale (-1 : K) (actualNorm x g) := by
    apply Euler.eq_of_logDerivative h.eq _ h.1
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale,coeff_zero_eq_constantCoeff_apply,
        h.1,pow_zero,one_mul]
    rw [← he,← map_mul,h.eq]
    ext j
    simp only [coeff_rescale,Ising3D.coeff_X_mul_derivative,mul_left_comm]
  have hm := congrArg (coeff n) ha
  rw [coeff_rescale,(Nat.odd_iff.mpr (by omega : n%2 = 1)).neg_one_pow,neg_one_mul] at hm
  linear_combination hm/2

namespace Infinity

variable {v : Point K} {P : Exp → ℕ → K} {y : K}
    (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1)

def numerator : Rows (integers K) :=
  fun n d => front a n d (twice_supported a hy hg n)

omit [CharZero K] in
theorem face_num (n : ℕ) :
    face (pLift p h₃) p.C p.R (numerator a hy hg) n = row a hy hg p h₃ n := by
  simp only [face,row,mon,numerator,map_mul,mul_assoc]

def raw (G : Rows (integers K)) (n : ℕ) (d : Exp) : K := G n d

def Band (G : Rows (integers K)) := ∀ n d, G n d ≠ 0 → n ≤ main d

def NormCoeffs (G : Rows (integers K)) := ∀ n, HasSum (scaled v p.χ n (raw G n))
  (coeff (2*n) (actualNorm x p.g))

theorem eval_face (G : Rows (integers K)) (n : ℕ) :
    ∑ d ∈ top n, scaled v p.χ n (raw G n) d =
      (integers K).subtype ((face (pLift p h₃) p.C p.R G n).eval p.E) := by
  rw [face,Polynomial.eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨hm,ha⟩ := mem_top.mp hd
  obtain ⟨h3,h4⟩ := Nat.add_eq_zero_iff.mp ha
  simp only [mon, Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    map_mul,map_pow]
  change _ = raw G n d * ((((p.D:K)/2)^(d 0)*(p.C:K)^(d 2)*(p.R:K)^(d 5))*(p.E:K)^(d 1))
  have h0 : (p.D:K)/2 = v 0 / p.χ := by rw [p.straight]; ring
  have hv : mono v d = v 0 ^ d 0 * v 1 ^ d 1 * v 2 ^ d 2 * v 5 ^ d 5 := by
    simp [mono, Fin.prod_univ_succ,h3,h4,mul_assoc]
  rw [scaled,hv,h0,p.mixed,p.rho,p.energy]
  rw [show p.χ^n = p.χ^(d 0+d 1+d 2+d 5) from congrArg (p.χ ^ ·) hm.symm]
  simp only [pow_add,div_eq_mul_inv,mul_inv]
  ring

theorem difference {G : Rows (integers K)} (h : Band G) (hs : NormCoeffs x p G)
    (hv : Small v) (hr : v 5 ≠ 0) (j : ℕ) :
    ‖coeff j (actualNorm x p.g) - (integers K).subtype
      ((coeff j (bonds (pLift p h₃) p.C p.R G)).eval p.E)‖ < 1 := by
  rw [bonds]
  by_cases hj : 2 ∣ j
  · obtain ⟨n,rfl⟩ := hj
    rw [coeff_expand_mul,coeff_mk]
    have hχ : 0 < ‖p.χ‖ := p.size.symm ▸ base_pos hr
    refine Row.congr (n := n) ?_ (norm_pos_iff.mp hχ) p.size hv
    refine ⟨raw G n,?_,hs n,eval_face p h₃ G n⟩
    intro d hd
    exact ⟨h _ _ (fun e => hd (by rw [raw,e]; rfl)),(G n d).property⟩
  · rw [coeff_expand_of_not_dvd _ _ _ hj,actual_odd x p.g hj]
    simp

omit [CharZero K] in
theorem bond_const {G : Rows (integers K)} (h : G 0 0 = 1) :
    constantCoeff (bonds (pLift p h₃) p.C p.R G) = 1 := by
  have hz : top 0 = {0} := by
    ext d
    rw [mem_top,Finset.mem_singleton,main,aux]
    constructor
    · intro h
      funext i
      fin_cases i <;> simp <;> omega
    · rintro rfl; simp
  rw [bonds,constantCoeff_expand,← coeff_zero_eq_constantCoeff_apply,coeff_mk,face,hz]
  simp [h,mon]

structure BasicTop where
  r : integers K
  root : r^2 = p.R
  G : Rows (integers K)
  band : Band G
  sums : NormCoeffs x p G
  one : G 0 0 = 1
  law : Recursion G (numerator a hy hg)
  signed : 6 * bonds (pLift p h₃) p.C p.R (numerator a hy hg) =
    Boundary.signed (Polynomial.C r) (Polynomial.C p.D) Polynomial.X (Polynomial.C p.C)

def BasicTop.top (h : BasicTop x a hy hg p h₃) (hv : Small v) (hr : v 5 ≠ 0) :
    TopIdentity x a hy hg p h₃ where
  r := h.r
  root := h.root
  N := bonds (pLift p h₃) p.C p.R h.G
  norm := Boundary.projected_of_signed (bond_const p h₃ h.one) (by
    rw [Boundary.euler_eq (bond_const p h₃ h.one) (h.law.eq _ _ _),h.signed])
  difference := difference x p h₃ h.band h.sums hv hr
  leading := fun n _ _ => by
    rw [← face_num]
    exact h.law.formal _ _ _ (bond_const p h₃ h.one) n

end Infinity

end Turns.Reversal.Straight
