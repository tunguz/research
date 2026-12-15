import EvansPacketSystem

/-! Fix the constant term exactly and solve the first nontrivial equation
on the complement of the stationary space. This makes the certified
polynomial residual quadratic at the singular point. -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Evans.Pack

def block (T : System) (k : Fin 20) (v : Vec) : Vec :=
  fun i => ∑ j, T.a i j k * v j

def first (T : System) (m : ℕ) (v u : Vec) : Vec :=
  block T 0 u + (m:ℝ)⁻¹ • block T 1 v

structure Launch (T : System) (v : Vec) : Prop where
  zero : block T 0 v = 0
  solve : ∀ (u : Vec) (m : ℕ), ∃ d : Vec,
    first T m v (u+d) = 0 ∧ ‖d‖ ≤ 10^6 * ‖first T m v u‖

def term (P : Curve) (k : ℕ) : Vec := fun i => (P i).coeff k

theorem coeff0_mul (p q : ℝ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero, eval_mul]

theorem coeff1_mul (p q : ℝ[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ]

theorem series0 (a : Vec) (m : ℕ) :
    (series a (localVar 0 m)).coeff 0 = a 0 ∧
    (series a (localVar 0 m)).coeff 1 = (m:ℝ)⁻¹ * a 1 := by
  have h (j : Fin 20) : C (a j) * localVar 0 m ^ j.val =
      C (a j * ((m:ℝ)⁻¹)^j.val) * X^j.val := by
    rw [localVar, Nat.cast_zero, map_zero, add_zero, mul_pow, ← C_pow, ← mul_assoc, ← map_mul]
  have e (k j : Fin 20) : k.val = j.val ↔ k = j := Fin.val_inj
  have hc (k : Fin 20) :
      (series a (localVar 0 m)).coeff k.val = a k * ((m:ℝ)⁻¹)^k.val := by
    simp only [series, h, finsetSum_coeff, coeff_C_mul_X_pow, e, sum_ite_eq,
      mem_univ, ite_true]
  exact ⟨by simpa using hc 0, by simpa [mul_comm] using hc 1⟩

theorem low_terms (T : System) (m : ℕ) (P : Curve) (i : Fin 20) :
    (discrepancy 0 m T.a T.g P i).coeff 0 = block T 0 (term P 0) i ∧
    (discrepancy 0 m T.a T.g P i).coeff 1 = first T m (term P 0) (term P 1) i := by
  have h0 (a : Vec) := (series0 a m).1
  have h1 (a : Vec) := (series0 a m).2
  simp only [discrepancy, coeff_sub, finsetSum_coeff, coeff1_mul, coeff0_mul, h0, h1,
    coeff_C, T.gzero, T.gone, zero_mul, mul_zero, add_zero, sub_zero,
    first, block, term, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_add_distrib,
    mul_assoc]
  simp

variable {T : System} {a : Grid} {g p : Row} {m : ℕ} {v : Vec}

def adjust (x d : Vec) : Curve := fun i => C (x i) + C (d i) * X

theorem adjust_terms (P : Curve) (x d : Vec) :
    term (P+adjust x d) 0 = term P 0 + x ∧ term (P+adjust x d) 1 = term P 1 + d := by
  constructor <;> funext i <;>
    simp [term, adjust, coeff_add, coeff_C, coeff_X]

theorem shift_first (h : Tracks T a g) (w : Window 0 m) (ht : check 0 m a g p)
    {x : Vec} (hx : ∀ i, |x i| ≤ 1/10^120) :
    ‖first T m (term (proposal p) 0 + x) (term (proposal p) 1)‖ ≤ 3/10^94 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3/10^94)).mpr
  intro i
  have hq : Cost (discrepancy 0 m T.a T.g (adjust x 0) i) (1/10^94) := by
    have hc := Cost.twenty (fun j => ((h.mat i j).full (h.aok i j) w).mul (Cost.const_le (hx j)))
    simpa [discrepancy, adjust] using hc.le (by norm_num : (20:ℝ)*(10^11*(1/10^120)) ≤ 1/10^94)
  have he := ((h.cost w ht i).add hq).coeff 1
  rw [← discrepancy_add, (low_terms T m _ i).2, (adjust_terms _ _ _).1,
    (adjust_terms _ _ _).2, add_zero] at he
  rw [Real.norm_eq_abs]
  exact he.trans (by norm_num)

theorem corrected (h : Tracks T a g) (w : Window 0 m) (ht : check 0 m a g p) (hv : Launch T v)
    (hl : ∀ i, |v i - term (proposal p) 0 i| ≤ 1/10^120) :
    ∃ P : Curve, term P 0 = v ∧
      (∀ i, |(P i).eval 1 - (proposal p i).eval 1| ≤ 1/10^87) ∧
      ∀ i u, |u| ≤ 1 → |(discrepancy 0 m T.a T.g P i).eval u| ≤ 2/10^70 * u^2 := by
  let x := v - term (proposal p) 0
  have hx : ∀ i, |x i| ≤ 1/10^120 := hl
  have he : term (proposal p) 0 + x = v := add_sub_cancel _ _
  have hs := shift_first h w ht hx
  rw [he] at hs
  obtain ⟨d, hd, hb⟩ := hv.solve (term (proposal p) 1) m
  have hd' (i : Fin 20) : |d i| ≤ 3/10^88 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm d i).trans (hb.trans (by linarith))
  have hQ (i) : Cost (adjust x d i) (1/10^87) :=
    ((Cost.const_le (hx i)).add ((Cost.const_le (hd' i)).mul Cost.var)).le (by norm_num)
  have hdQ (i) : Cost (derivative (adjust x d i)) (1/10^87) := by
    simpa [adjust] using (Cost.const_le (hd' i)).le (by norm_num : (3:ℝ)/10^88 ≤ 1/10^87)
  have h0 := (adjust_terms (proposal p) x d).1.trans he
  refine ⟨_,h0,?_,?_⟩
  · intro i
    rw [Pi.add_apply, eval_add, add_sub_cancel_left]
    exact (hQ i).val (by norm_num)
  · intro i u hu
    apply (h.adjust w ht hQ hdQ i).square _ _ hu
    · rw [(low_terms T m _ i).1, h0, hv.zero, Pi.zero_apply]
    · rw [(low_terms T m _ i).2, h0, (adjust_terms _ _ _).2, hd, Pi.zero_apply]

#print axioms low_terms
#print axioms corrected
end PC3461.Evans.Pack
