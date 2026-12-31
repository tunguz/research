import Turns.ReversalProjectionMomentsSpecialize
import Turns.ReversalProjectionMomentsLog

/-!
# Saturated terms of the active-axis order bound

A monomial of t-degree n has total negative phase degree at most n.
Equality on the chosen axes is therefore a multiplicative condition.
Inside the saturated two-axis face the two edges are multiplicative
as well. Inclusion-exclusion separates the coefficient with both
axes active from these three specializations.
-/
noncomputable section
namespace Turns.Projection.Jet
open PowerSeries Finset Turns.Reversal.ProjectionMoments

inductive Face
  | one | both | left | right
  deriving DecidableEq

namespace Face
variable {R k : Type*} [CommRing R] [CommRing k] (m : Face) (φ : R →+* k)

def pick (n : ℕ) (e : Exponents) : Prop :=
  match m with
  | one => e.1 + n = 0
  | both => e.1 + e.2.1 + n = 0
  | left => e.1 + n = 0 ∧ e.2.1 = 0
  | right => e.2.1 + n = 0 ∧ e.1 = 0

instance (n : ℕ) (e : Exponents) : Decidable (m.pick n e) := by
  unfold pick
  cases m <;> infer_instance

theorem pick_add {i j : ℕ} {a b : Exponents} (ha : cost a ≤ i) (hb : cost b ≤ j) :
    m.pick (i+j) (a+b) ↔ m.pick i a ∧ m.pick j b := by
  unfold cost at *
  cases m <;> simp only [pick,Prod.fst_add,Prod.snd_add] <;> omega

def project (n : ℕ) : Phases R →+ k where
  toFun f := f.coeff.sum fun e x => if m.pick n e then φ x else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> intros <;> split <;> simp

theorem single (n : ℕ) (e : Exponents) (a : R) :
    m.project φ n (AddMonoidAlgebra.single e a) = if m.pick n e then φ a else 0 := by
  change (AddMonoidAlgebra.single e a).coeff.sum (fun x y => if m.pick n x then φ y else 0) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem mul {f g : Phases R} {i j : ℕ} (hf : Bounded f i) (hg : Bounded g j) :
    m.project φ (i+j) (f*g) = m.project φ i f * m.project φ j g := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  rw [Finsupp.sum_mul]
  simp only [Finsupp.mul_sum,map_finsuppSum,AddMonoidAlgebra.single_mul_single,
    single,map_mul]
  change _ = (f.coeff.sum fun e x => if m.pick i e then φ x else 0) *
    (g.coeff.sum fun e x => if m.pick j e then φ x else 0)
  rw [Finsupp.sum_mul]
  apply Finsupp.sum_congr
  intro a ha
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro b hb
  simp only [m.pick_add (hf a ha) (hg b hb)]
  by_cases h : m.pick i a <;> by_cases k : m.pick j b <;> simp [h,k]

def lower : First R →+ k⟦X⟧ where
  toFun f := mk fun n => m.project φ n (coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem lower_coeff (f : First R) (n : ℕ) :
    coeff n (m.lower φ f) = m.project φ n (coeff n f) := by simp [lower]

theorem lower_mul {f g : First R} (hf : Low f) (hg : Low g) :
    m.lower φ (f*g) = m.lower φ f * m.lower φ g := by
  ext n
  rw [lower_coeff, coeff_mul, map_sum, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  rw [lower_coeff,lower_coeff, ← m.mul φ (hf _) (hg _),mem_antidiagonal.mp hij]

def push : Double R →+ k⟦X⟧⟦X⟧ where
  toFun f := mk fun n => m.lower φ (coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem push_coeff (f : Double R) (n : ℕ) :
    coeff n (m.push φ f) = m.lower φ (coeff n f) := by simp [push]

theorem push_mul {f g : Double R} (hf : Good f) (hg : Good g) :
    m.push φ (f*g) = m.push φ f * m.push φ g := by
  ext1 n
  rw [push_coeff, coeff_mul, map_sum, coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [push_coeff,push_coeff,m.lower_mul φ (hf _) (hg _)]

theorem proj_one : m.project φ 0 1 = 1 := by
  change m.project φ 0 (AddMonoidAlgebra.single 0 1) = 1
  rw [single]
  cases m <;> simp [pick]

theorem lower_one : m.lower φ 1 = 1 := by
  ext n
  rw [lower_coeff, coeff_one,coeff_one]
  split
  · subst n; exact proj_one m φ
  · simp

theorem push_one : m.push φ 1 = 1 := by
  ext1 n
  rw [push_coeff, coeff_one,coeff_one]
  split
  · exact lower_one m φ
  · simp

theorem push_pow {f : Double R} (hf : Good f) (n : ℕ) :
    m.push φ (f^n) = m.push φ f ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,push_one]
  | succ n ih => rw [pow_succ,pow_succ,m.push_mul φ (hf.pow n) hf,ih]

theorem push_constant {f : Double R} (h : constantCoeff f = 1) :
    constantCoeff (m.push φ f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,push_coeff,coeff_zero_eq_constantCoeff_apply,h,lower_one]

theorem push_log [Algebra ℚ R] [Algebra ℚ k] {f : Double R} (hf : Good f)
    (h : constantCoeff f = 1) : m.push φ (logOf f) = logOf (m.push φ f) := by
  have h₁ : constantCoeff (1-f) = 0 := by simp [h]
  have h₂ : constantCoeff (1-m.push φ f) = 0 := by simp [m.push_constant φ h]
  ext1 n
  rw [push_coeff]
  have e₁ := Axis.coeff_log_complement _ h₁ n
  have e₂ := Axis.coeff_log_complement _ h₂ n
  rw [sub_sub_cancel] at e₁ e₂
  rw [e₁,e₂,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← Algebra.smul_def,map_rat_smul,← push_coeff,m.push_pow φ (good_one.sub hf),
    map_sub,push_one,Algebra.smul_def]

end Face
end Turns.Projection.Jet
