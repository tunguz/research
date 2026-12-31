import Turns.ReversalMixedAxisThirdProject
import Turns.ReversalProjectionRows

/-!
# Saturating all three axes at once

The lower and push maps specialize the construction of ReversalProjectionFace
to the total negative degree of the three axes. A Boolean at each axis allows
that inverse phase (true) or forces its exponent to zero (false). In contrast
to a two-axis face, every positive phase power disappears.
-/
noncomputable section
namespace Turns.ReversalMixed.Third

structure Mask where
  i : Bool
  j : Bool
  k : Bool

namespace Mask
open PowerSeries Finset Turns.Reversal.ProjectionMoments
variable {R k : Type*} [CommRing R] [CommRing k] (m : Mask) (φ : R →+* k)

def pick (n : ℕ) (e : Exponents) : Prop :=
  e.1+e.2.1+e.2.2+n = 0 ∧
    (m.i = true ∨ e.1 = 0) ∧ (m.j = true ∨ e.2.1 = 0) ∧ (m.k = true ∨ e.2.2 = 0)

instance (n : ℕ) (e : Exponents) : Decidable (m.pick n e) := by
  unfold pick
  infer_instance

theorem pick_add {i j : ℕ} {a b : Exponents} (ha : cost a ≤ i) (hb : cost b ≤ j) :
    m.pick (i+j) (a+b) ↔ m.pick i a ∧ m.pick j b := by
  have hx : a.1+a.2.1+a.2.2+i ≥ 0 ∧ b.1+b.2.1+b.2.2+j ≥ 0 := by
    unfold cost at *
    omega
  have hn (e : Exponents) (n : ℕ) (h : cost e ≤ n) (he : e.1+e.2.1+e.2.2+n = 0) :
      e.1 ≤ 0 ∧ e.2.1 ≤ 0 ∧ e.2.2 ≤ 0 := by unfold cost at h; omega
  by_cases h : a.1+a.2.1+a.2.2+i = 0 ∧ b.1+b.2.1+b.2.2+j = 0
  · have ha' := hn a i ha h.1
    have hb' := hn b j hb h.2
    simp only [pick,Prod.fst_add,Prod.snd_add]
    have he : a.1+b.1+(a.2.1+b.2.1)+(a.2.2+b.2.2)+↑(i+j) = (0:ℤ) := by omega
    rw [h.1,h.2,he,
      show a.1+b.1 = 0 ↔ a.1 = 0 ∧ b.1 = 0 by omega,
      show a.2.1+b.2.1 = 0 ↔ a.2.1 = 0 ∧ b.2.1 = 0 by omega,
      show a.2.2+b.2.2 = 0 ↔ a.2.2 = 0 ∧ b.2.2 = 0 by omega]
    simp only [or_and_left, true_and, and_left_comm, and_assoc]
  · simp only [pick,Prod.fst_add,Prod.snd_add]
    constructor
    · intro hh; exfalso; have := hh.1; omega
    · intro hh; exact (h ⟨hh.1.1,hh.2.1⟩).elim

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
  toFun f := PowerSeries.mk fun n => m.project φ n (coeff n f)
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
  toFun f := PowerSeries.mk fun n => m.lower φ (coeff n f)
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
  simp [pick]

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

variable (D : Input R)
open Input

def point (k : Type*) [CommRing k] (_ : Mask) (_ : Fin 3) : k := 0

def slope (k : Type*) [CommRing k] (m : Mask) : Fin 3 → k :=
  ![if m.i then 1 else 0, if m.j then 1 else 0, if m.k then 1 else 0]

theorem pV (i : Fin 3) : m.project φ 0 (V i) = m.point k i := by
  rw [V,single]
  fin_cases i <;> simp [pick,axis,point]

theorem pW (i : Fin 3) : m.project φ 1 (W i) = m.slope k i := by
  rw [W,single]
  fin_cases i <;> simp [pick,axis,slope]

theorem pC (x : R) : m.project φ 0 (const x) = φ x := by
  rw [const,single]
  simp [pick]

theorem pC₁ (x : R) : m.project φ 1 (const x) = 0 := by
  rw [const,single]
  simp [pick]

theorem p₁ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 1) :
    m.project φ 1 (a*b) = m.project φ 0 a * m.project φ 1 b := m.mul φ ha hb

theorem p₀ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 0) :
    m.project φ 0 (a*b) = m.project φ 0 a * m.project φ 0 b := m.mul φ ha hb

theorem pw (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 0 (D.w i) = 1 - m.point k i := by
  rw [w,map_sub,pC,map_add,map_one,ha,add_zero,pV]

theorem pS (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 1 (D.S i) = (1+m.point k i)^2 * m.slope k i := by
  have hz : Bounded (D.w i - const 2) 0 := by
    rw [sub_eq_add_neg]
    exact (D.w_bound i).add (cc _).neg
  rw [S,sq,m.p₁ φ (hz.mul hz) (wc i),m.p₀ φ hz hz,map_sub,pC,map_ofNat,pw _ _ _ ha,pW]
  ring

theorem pair (i j : Fin 3) :
    m.project φ 1 (D.pair i j) =
      m.point k i*m.slope k j + m.point k j*m.slope k i := by
  have hz : m.project φ 1 1 = 0 := m.pC₁ φ 1
  rw [pair_identity,map_sub,map_add,map_add,hz,m.p₁ φ (vc i) (wc j),
    m.p₁ φ (vc j) (wc i),pV,pV,pW,pW,zero_add,sub_zero]

theorem push_C (a : First R) : m.push φ (C a) = C (m.lower φ a) := by
  ext1 n
  rw [push_coeff,coeff_C,coeff_C]
  split <;> simp

theorem push_X : m.push φ X = X := by
  ext1 n
  rw [push_coeff,coeff_X,coeff_X]
  split <;> simp [lower_one]

theorem push_zeroTerm (a : Phases R) : m.push φ (zeroTerm a) = C (C (m.project φ 0 a)) := by
  rw [zeroTerm,push_C]
  congr 1
  ext1 n
  rw [lower_coeff,coeff_C,coeff_C]
  split
  · subst n; rfl
  · simp

theorem push_firstTerm (a : Phases R) :
    m.push φ (firstTerm a) = C (C (m.project φ 1 a) * X) := by
  rw [firstTerm,push_C]
  congr 1
  ext1 n
  rw [lower_coeff,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X]
  split
  · subst n; simp
  · simp

end Mask
end Turns.ReversalMixed.Third
