import EvansTrace

/-! Transfer only the five solution columns. One copy of the error
allowance also covers the small discontinuity between successive trials. -/
open Polynomial Set Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Evans.Pack

def fee : ℝ := 1/10^57
theorem fee_pos : 0 < fee := by norm_num [fee]

variable {T : System} {a : Grid} {g : Row} {m : ℕ} {v : Vec} {l r : Values}
    {j : Fin 5} {b d : ℝ}

def Near (Y : Trace T v) (D : Fence T) (x e : ℝ) (r : Row) :=
  ∀ i, |Y.y x i - point r i| ≤ e*D.d x i

theorem spare (D : Fence T) (i : Fin 20) (hb : b ∈ Icc (1/2^20:ℝ) 1) :
    1/10^80 ≤ fee * D.d b i := by
  have hl := D.low b ⟨lt_of_lt_of_le (by norm_num) hb.1,hb.2⟩ i
  unfold fee
  linarith [hb.1]

theorem Near.next {Y : Trace T v} {D : Fence T} {r s : Row} (h : Near Y D b d r)
    (hb : b ∈ Icc (1/2^20:ℝ) 1) (hj : ∀ i, |point r i - point s i| ≤ 1/10^80) :
    Near Y D b (d+fee) s := by
  intro i
  rw [add_mul]
  exact (abs_sub_le _ (point r i) _).trans (add_le_add (h i) ((hj i).trans (spare D i hb)))

theorem window_end {c : ℕ} (w : Window c m) :
    1/(m:ℝ) ∈ Icc (1/2^20:ℝ) 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast w.pos
  exact ⟨one_div_le_one_div_of_le hm (by exact_mod_cast w.cap),
    (div_le_one hm).mpr (by exact_mod_cast w.pos)⟩

theorem first_step (h : Tracks T a g) (w : Window 0 m) (hw : Piece 0 m a g l r)
    (hv : Launch T v) (hl : ∀ i, |v i - point (l j) i| ≤ 1/10^120)
    (Y : Trace T v) (D : Fence T) :
    Near Y D (1/m) (fee+fee) (r j) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast w.pos
  obtain ⟨p,hp⟩ := hw
  have he (i) : term (proposal (p j)) 0 i = point (l j) i := by
    have h1 := (segment_edges hp j i).1
    have h2 := proposal_eval (p j) i (edge 0 true)
    rw [h1] at h2
    simpa [term, coeff_zero_eq_eval_zero, edge, point] using h2
  obtain ⟨P,h0,h1,h2⟩ := corrected h w (hp j).1 hv (fun i => by rw [he]; exact hl i)
  have hb := window_end w
  obtain ⟨t,ht,ht0,ht1⟩ := ((trace_start Y P D m h0 fee_pos).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (one_div_pos.mpr hm)))).exists
  have hr := trace_compare Y P D w.pos ht0 ht1 hb.2 fee_pos (c := 0) ht
  have hf (x) (hx : x ∈ Ico t (1/(m:ℝ))) (i) :
      |(discrepancy 0 m T.a T.g P i).eval (arg 0 m x)| < fee*x^2 := by
    have hx0 : 0 < x := ht0.trans_le hx.1
    have hx1 : (m:ℝ)*x < 1 := (lt_div_iff₀' hm).mp hx.2
    simp only [arg, Nat.cast_zero, sub_zero]
    apply (h2 i _ (by rw [abs_of_pos (by positivity)]; exact hx1.le)).trans_lt
    rw [mul_pow, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hm2 : (m:ℝ)^2 ≤ (2^20:ℝ)^2 :=
      pow_le_pow_left₀ hm.le (by exact_mod_cast w.cap) 2
    unfold fee
    linarith
  intro i
  have hx := hr hf i
  have hq : approx 0 m P (1/m) i = (P i).eval 1 := by
    rw [approx, arg, Nat.cast_zero, sub_zero, mul_one_div_cancel hm.ne']
  have hp1 : (proposal (p j) i).eval 1 = point (r j) i := by
    simpa [point, (segment_edges hp j i).2] using proposal_eval (p j) i 1
  rw [hq] at hx
  rw [add_mul, ← hp1]
  exact (abs_sub_le _ ((P i).eval 1) _).trans
    (add_le_add hx ((h1 i).trans ((by norm_num : (1:ℝ)/10^87 ≤ 1/10^80).trans (spare D i hb))))

theorem ordinary_step (h : Tracks T a g) (w : Window 3 (4*m)) (hw : Piece 3 (4*m) a g l r)
    (Y : Trace T v) (D : Fence T) (hd : fee ≤ d)
    (hl : Near Y D (1/(↑(2*m:ℕ))) d (l j)) : Near Y D (1/m) d (r j) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := w.pos; omega)
  let x₀ := 1/(↑(2*m:ℕ):ℝ)
  let x₁ := 1/(m:ℝ)
  have hx0 : 0 < x₀ := by unfold x₀; push_cast; positivity
  have h01 : x₀ ≤ x₁ := one_div_le_one_div_of_le hm (by push_cast; linarith)
  have hx1 : x₁ ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast (show 0 < m by have := w.pos; omega))
  have e0 : arg 3 (4*m) x₀ = -1 := by unfold arg x₀; push_cast; field_simp; ring
  have e1 : arg 3 (4*m) x₁ = 1 := by unfold arg x₁; push_cast; field_simp; ring
  obtain ⟨p,hp⟩ := hw
  let P := proposal (p j)
  have h0 (i) : approx 3 (4*m) P x₀ i = point (l j) i := by
    have h2 := proposal_eval (p j) i (edge 3 true)
    rw [(segment_edges hp j i).1] at h2
    rw [approx, e0]
    simpa [edge, point] using h2
  have h1 (i) : approx 3 (4*m) P x₁ i = point (r j) i := by
    rw [approx, e1]
    simpa [point, (segment_edges hp j i).2] using proposal_eval (p j) i 1
  intro i
  rw [← h1 i]
  refine trace_compare Y P D w.pos hx0 h01 hx1 (fee_pos.trans_le hd) (c := 3)
    (fun j => by rw [h0]; exact hl j) ?_ i
  intro x hx j'
  have harg : |arg 3 (4*m) x| ≤ 1 := by
    have hmono : Monotone (arg 3 (4*m)) := fun _ _ h =>
      sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) _
    exact abs_le.mpr ⟨e0 ▸ hmono hx.1, e1 ▸ hmono hx.2.le⟩
  apply ((h.cost w (hp j).1 j').val harg).trans_lt
  have hx2 : (1/2^20:ℝ) ≤ x :=
    (window_end w).1.trans ((one_div_le_one_div_of_le (by push_cast; positivity : (0:ℝ)<↑(2*m:ℕ))
      (by push_cast; linarith : (↑(2*m:ℕ):ℝ) ≤ ↑(4*m:ℕ))).trans hx.1)
  apply lt_of_lt_of_le _ (mul_le_mul hd (pow_le_pow_left₀ (by norm_num) hx2 2)
    (by positivity) (fee_pos.le.trans hd))
  norm_num [fee]

#print axioms first_step
#print axioms ordinary_step
end PC3461.Evans.Pack
