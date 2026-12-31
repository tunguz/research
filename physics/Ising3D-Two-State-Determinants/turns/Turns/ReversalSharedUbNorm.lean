import Turns.ReversalSharedUbLinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From vanishing rows to balanced linear forms

Use negative logarithms of norms. Zero coordinates among d, t, r, j receive a
common finite value above the weights of all nonzero monomials. Each row has
a monomial independent of these coordinates, so the replacement never
creates a minimum.
-/

namespace Turns.Reversal.Ub.Trop

variable {K : Type*} [NormedField K]

private theorem norm_ordAux [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ < 1)
    (k n : ℕ) (h : ordAux k n < k) :
    ‖(n : K)‖ = ‖(3 : K)‖ ^ ordAux k n := by
  induction k generalizing n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    rw [ordAux] at h ⊢
    split at h
    · rename_i hn
      have he : (n : K) = 3 * ((n / 3 : ℕ) : K) := by
        rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, Nat.mul_div_cancel'
          (Nat.dvd_of_mod_eq_zero hn)]
      rw [ite_eq_left hn, he, norm_mul, ih _ (Nat.lt_of_succ_lt_succ h), pow_succ']
    · rename_i hn
      have hu : ¬ (3 : ℤ) ∣ (n : ℤ) := by omega
      simpa only [ite_eq_right hn, pow_zero, Int.cast_natCast] using Ub.norm_unit h₃ hu

private theorem norm_ord [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ < 1)
    {c : ℤ} (h : ord c < 60) : ‖(c : K)‖ = ‖(3 : K)‖ ^ ord c := by
  refine Eq.trans ?_ (norm_ordAux h₃ _ _ h)
  rcases Int.natAbs_eq c with he | he
  · exact congrArg norm ((congrArg (Int.cast : ℤ → K) he).trans (Int.cast_natCast _))
  · have he' := congrArg (Int.cast : ℤ → K) he
    rw [he', Int.cast_neg, Int.cast_natCast, norm_neg]

private noncomputable def value (x : K) : ℝ := -Real.log ‖x‖

private noncomputable def coord (M : ℝ) (x : K) : ℝ :=
  if ‖x‖ = 0 then M else value x

private noncomputable def point (M : ℝ) (d t r j f y : K) : Pt :=
  ⟨coord M d, coord M t, coord M r, coord M j, value (3 : K), value f, value y⟩

private lemma coord_pos {M : ℝ} (hM : 0 < M) {x : K} (hx : ‖x‖ < 1) :
    0 < coord M x := by
  unfold coord
  split
  · exact hM
  · rename_i hn
    exact neg_pos.mpr (Real.log_neg ((norm_nonneg _).lt_of_ne (Ne.symm hn)) hx)

private lemma value_mul {x y : K} (h : x * y ≠ 0) :
    value (x * y) = value x + value y := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  rw [value, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add]
  rfl

private lemma value_pow (x : K) (k : ℕ) : value (x ^ k) = (k : ℝ) * value x := by
  rw [value, norm_pow, Real.log_pow, value, mul_neg]

private lemma coord_pow (M : ℝ) {x : K} {k : ℕ} (h : x ^ k ≠ 0) :
    value (x ^ k) = (k : ℝ) * coord M x := by
  by_cases hx : x = 0
  · have hk : k = 0 := by
      by_contra hn
      exact h ((pow_eq_zero_iff hn).mpr hx)
    simp only [value_pow, hk, Nat.cast_zero, zero_mul]
  · rw [value_pow, coord, ite_eq_right (norm_ne_zero_iff.mpr hx)]

private lemma coord_zero {M : ℝ} (hM : 0 < M) {x : K} {k : ℕ} (h : x ^ k = 0) :
    M ≤ (k : ℝ) * coord M x := by
  have hk : k ≠ 0 := by rintro rfl; simp at h
  rw [(pow_eq_zero_iff hk).mp h, coord, norm_zero, ite_eq_left rfl]
  exact le_mul_of_one_le_left hM.le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk))

variable {d t r j f y : K}

private lemma term_value [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ < 1)
    (M : ℝ) {m : Term} (hv : m.valid = true) (he : m.eval d t r j f y ≠ 0) :
    m.lin.eval (point M d t r j f y) = value (m.eval d t r j f y) := by
  have h := (of_decide_eq_true hv).2.1
  have hc : value (m.c : K) = (ord m.c : ℝ) * value (3 : K) := by
    rw [value, norm_ord h₃ h, Real.log_pow, value, mul_neg]
  unfold Term.eval at he ⊢
  obtain ⟨hx,_⟩ := mul_ne_zero_iff.mp he
  obtain ⟨hj,_⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨hr,hj'⟩ := mul_ne_zero_iff.mp hj
  obtain ⟨ht,hr'⟩ := mul_ne_zero_iff.mp hr
  obtain ⟨hd,ht'⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨_,hd'⟩ := mul_ne_zero_iff.mp hd
  rw [value_mul he, value_mul hx, value_mul hj, value_mul hr, value_mul ht, value_mul hd,
    hc, coord_pow M hd', coord_pow M ht', coord_pow M hr', coord_pow M hj',
    value_pow f, value_pow y]
  simp only [Lin.eval, Term.lin, point, Int.cast_natCast]
  abel

private lemma anchor_ne [CharZero K] (hf : f ≠ 0) (hy : y ≠ 0)
    {m : Term} (hv : m.valid = true)
    (ha : m.d = 0 ∧ m.t = 0 ∧ m.r = 0 ∧ m.j = 0) : m.eval d t r j f y ≠ 0 := by
  have hc : (m.c : K) ≠ 0 := Int.cast_ne_zero.mpr (of_decide_eq_true hv).1
  simp only [Term.eval, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, pow_zero, mul_one]
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hf)) (pow_ne_zero _ hy)

private lemma term_zero [CharZero K] {M : ℝ} (hM : 0 < M)
    (hf : f ≠ 0) (hy : y ≠ 0) (hp : Pos (point M d t r j f y))
    {m : Term} (hv : m.valid = true) (he : m.eval d t r j f y = 0) :
    M ≤ m.lin.eval (point M d t r j f y) := by
  have hc : (m.c : K) ≠ 0 := Int.cast_ne_zero.mpr (of_decide_eq_true hv).1
  rcases (of_decide_eq_true hv).2.2 with ⟨hf',hy'⟩ | ha
  · simp only [Term.eval, hf', hy', pow_zero, mul_one, mul_eq_zero, hc, false_or] at he
    simp only [Lin.eval, Term.lin, point, Int.cast_natCast, hf', hy', Nat.cast_zero,
      Int.cast_zero, zero_mul, add_zero]
    simp only [Pos, point] at hp
    obtain ⟨hd,ht,hr,hj,hg⟩ := hp
    have hd' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m.d) hd.le
    have ht' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m.t) ht.le
    have hr' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m.r) hr.le
    have hj' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m.j) hj.le
    have hg' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (ord m.c)) hg.le
    rcases he with ((h | h) | h) | h <;>
      linarith only [coord_zero hM h, hd', ht', hr', hj', hg']
  · exact (anchor_ne hf hy hv ha he).elim

private lemma above {α : Type*} (w : α → ℝ) (l : List α) :
    ∃ M : ℝ, 0 < M ∧ ∀ m ∈ l, w m < M := by
  induction l with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons m l ih =>
    obtain ⟨M,hM,h⟩ := ih
    refine ⟨max M (w m + 1), hM.trans_le (le_max_left _ _), ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (lt_add_one _).trans_le (le_max_right _ _)
    · exact (h n hn).trans_le (le_max_left _ _)

private lemma sum_lt [IsUltrametricDist K] {a : ℝ} (ha : 0 < a)
    (l : List K) (h : ∀ x ∈ l, ‖x‖ < a) : ‖l.sum‖ < a := by
  induction l with
  | nil => simpa only [List.sum_nil, norm_zero] using ha
  | cons x l ih =>
    rw [List.sum_cons]
    exact Ub.add_lt (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma partner [IsUltrametricDist K] (v : Term → K) {l : List Term}
    (hn : (l.map Term.lin).Nodup) (he : (l.map v).sum = 0) {m : Term}
    (hm : m ∈ l) (hm' : v m ≠ 0) :
    ∃ n ∈ l, n.lin ≠ m.lin ∧ ‖v m‖ ≤ ‖v n‖ := by
  have hp := List.perm_cons_erase hm
  have hnd : m.lin ∉ (l.erase m).map Term.lin :=
    (List.nodup_cons.mp ((hp.map Term.lin).nodup hn)).1
  rw [(hp.map v).sum_eq, List.map_cons, List.sum_cons] at he
  by_contra h
  have hs : ‖((l.erase m).map v).sum‖ < ‖v m‖ := by
    refine sum_lt (norm_pos_iff.mpr hm') _ ?_
    intro x hx
    obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hx
    apply lt_of_not_ge
    intro hle
    exact h ⟨n, hp.mem_iff.mpr (List.mem_cons_of_mem _ hn'),
      fun heq => hnd (List.mem_map.mpr ⟨n, hn', heq⟩), hle⟩
  rw [eq_neg_of_add_eq_zero_right he, norm_neg] at hs
  exact hs.false

/-- Simultaneous tropicalization of the matched rows, including the case when
some of the four small coordinates vanish. -/
theorem tropicalize {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {d t r j f y : K} (h₃ : ‖(3 : K)‖ < 1)
    (hd : ‖d‖ < 1) (ht : ‖t‖ < 1) (hr : ‖r‖ < 1) (hj : ‖j‖ < 1)
    (hf : f ≠ 0) (hy : y ≠ 0) (L : List (List Term))
    (hv : ∀ l ∈ L, ∀ m ∈ l, m.valid = true)
    (hn : ∀ l ∈ L, (l.map Term.lin).Nodup)
    (ha : ∀ l ∈ L, ∃ m ∈ l, m.d = 0 ∧ m.t = 0 ∧ m.r = 0 ∧ m.j = 0)
    (he : ∀ l ∈ L, (l.map (fun m => m.eval d t r j f y)).sum = 0) :
    ∃ p : Pt, Pos p ∧ ∀ l ∈ L, Balanced p (l.map Term.lin) := by
  let v (m : Term) := m.eval d t r j f y
  obtain ⟨M,hM,hB⟩ := above (fun m => value (v m)) L.flatten
  have h₃' : 0 < ‖(3 : K)‖ := norm_pos_iff.mpr (by norm_num)
  have hp : Pos (point M d t r j f y) :=
    ⟨coord_pos hM hd, coord_pos hM ht, coord_pos hM hr, coord_pos hM hj,
      neg_pos.mpr (Real.log_neg h₃' h₃)⟩
  refine ⟨_, hp, ?_⟩
  intro l hl a ha'
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha'
  by_cases hm' : v m = 0
  · obtain ⟨n,hn',hn₀⟩ := ha l hl
    have hne : v n ≠ 0 := anchor_ne hf hy (hv l hl n hn') hn₀
    have hlt : n.lin.eval (point M d t r j f y) < m.lin.eval (point M d t r j f y) := by
      rw [term_value h₃ M (hv l hl n hn') hne]
      exact (hB n (List.mem_flatten.mpr ⟨l, hl, hn'⟩)).trans_le
        (term_zero hM hf hy hp (hv l hl m hm) hm')
    exact ⟨n.lin, List.mem_map.mpr ⟨n,hn',rfl⟩, fun h => hlt.ne (by rw [h]), hlt.le⟩
  · obtain ⟨n,hn',hne,hle⟩ := partner v (hn l hl) (he l hl) hm hm'
    have hne' := norm_pos_iff.mp ((norm_pos_iff.mpr hm').trans_le hle)
    refine ⟨n.lin, List.mem_map.mpr ⟨n,hn',rfl⟩, hne, ?_⟩
    rw [term_value h₃ M (hv l hl n hn') hne', term_value h₃ M (hv l hl m hm) hm']
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hm') hle)

end Turns.Reversal.Ub.Trop
