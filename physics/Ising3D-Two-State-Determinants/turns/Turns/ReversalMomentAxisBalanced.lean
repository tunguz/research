import Turns.ReversalMomentAxisFaceSymbol

/-!
# Refined support on the first axis at x = j = q = 0

The grading w+2d₁ ignores τ. A first-axis off-diagonal term can
have degree −1. The other two off-diagonal terms have degree at
least 1, and the diagonal involving just these two axes has degree
at least 2. Thus the full symbol and its logarithm have no terms
of negative degree in this grading.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Finset LastPole.Tensor

namespace Balance

variable {R : Type*} [CommRing R] {s t u : ℤ}

def Good (s : ℤ) (F : Ph R) : Prop := ∀ i ∈ F.coeff.support, s ≤ i.1 + 2*i.2.2.1

theorem good_zero : Good s (0 : Ph R) := by simp [Good]

theorem good_single (i : Ix) (r : R) (h : s ≤ i.1 + 2*i.2.2.1) :
    Good s (AddMonoidAlgebra.single i r) := by
  intro j hj
  rw [AddMonoidAlgebra.coeff_single] at hj
  have hji : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
  rwa [hji]

theorem good_one : Good 0 (1 : Ph R) := good_single 0 1 (by decide)

variable {F G : Ph R}

theorem Good.add (hf : Good s F) (hg : Good s G) : Good s (F+G) := by
  intro i hi
  by_contra h
  have hF := Finsupp.notMem_support_iff.mp (fun h' => h (hf i h'))
  have hG := Finsupp.notMem_support_iff.mp (fun h' => h (hg i h'))
  exact Finsupp.mem_support_iff.mp hi (by simp [hF,hG])

theorem Good.neg (hf : Good s F) : Good s (-F) := by
  intro i hi
  apply hf
  simpa using hi

theorem Good.mul (hf : Good s F) (hg : Good t G) (h : u ≤ s+t) : Good u (F*G) := by
  intro e he
  by_contra h'
  apply Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply ite_eq_right
  rintro rfl
  apply h'
  simp only [Prod.fst_add, Prod.snd_add]
  have := hf i hi
  have := hg j hj
  omega

theorem good_sum {ι : Type*} {a : Finset ι} {f : ι → Ph R}
    (h : ∀ i ∈ a, Good s (f i)) : Good s (∑ i ∈ a, f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [sum_empty]; exact good_zero
  | @insert i a hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def Series (s : ℤ) (F : S R) : Prop := ∀ n, Good s (coeff n F)

variable {A B : S R}

theorem series_C {a : Ph R} (ha : Good s a) : Series s (C a) := by
  intro n
  rw [coeff_C]
  split
  · exact ha
  · exact good_zero

theorem series_one : Series 0 (1 : S R) := by simpa using series_C (good_one (R:=R))

theorem series_X : Series 0 (X : S R) := by
  intro n
  rw [coeff_X]
  split
  · exact good_one
  · exact good_zero

theorem Series.weaken (ha : Series s A) (h : t ≤ s) : Series t A :=
  fun n i hi => h.trans (ha n i hi)

theorem Series.add (ha : Series s A) (hb : Series s B) : Series s (A+B) := by
  intro n
  rw [map_add]
  exact (ha n).add (hb n)

theorem Series.sub (ha : Series s A) (hb : Series s B) : Series s (A-B) := by
  intro n
  rw [map_sub,sub_eq_add_neg]
  exact (ha n).add (hb n).neg

theorem Series.mul (ha : Series s A) (hb : Series t B) (h : u ≤ s+t) : Series u (A*B) := by
  intro n
  rw [coeff_mul]
  exact good_sum fun i _ => (ha i.1).mul (hb i.2) h

theorem Series.prod (ha : Series 0 A) (hb : Series 0 B) : Series 0 (A*B) :=
  ha.mul hb (by decide)

theorem Series.pow (ha : Series 0 A) (j : ℕ) : Series 0 (A^j) := by
  induction j with
  | zero => rw [pow_zero]; exact series_one
  | succ n ih => rw [pow_succ]; exact ih.prod ha

theorem Series.log [Algebra ℚ R] (ha : Series 0 A) (h₀ : constantCoeff A = 1) :
    Series 0 (logOf A) := by
  intro n
  have h := Axis.coeff_log_complement (1-A) (by simp [h₀]) n
  rw [sub_sub_cancel] at h
  rw [h]
  refine good_sum fun i _ => Good.mul (s:=0) ?_ (((series_one.sub ha).pow i) n) (by decide)
  exact good_single 0 (algebraMap ℚ R _) (by decide)

theorem series_scalar (x : R) : Series 0 (scalar x) :=
  (series_C (good_single 0 x (s:=0) (by decide))).prod series_X

theorem series_v (i : Ix) (hi : s ≤ i.1 + 2*i.2.2.1) : Series s (v i : S R) :=
  series_C (good_single i _ hi)

theorem series_D (i : Fin 3) : Series 0 (D i : S R) :=
  series_v _ (by fin_cases i <;> decide)

theorem series_w : Series 1 (w : S R) := series_v _ (by decide)
theorem series_τ : Series 0 (τ : S R) := series_v _ (by decide)

theorem series_two : Series 0 (2 : S R) := by
  rw [show (2:S R) = 1+1 by ring]
  exact series_one.add series_one

theorem series_eight : Series 0 (8 : S R) := by
  rw [show (8:S R) = 2*2*2 by ring]
  exact (series_two.prod series_two).prod series_two

theorem series_W (i : Fin 3) : Series 0 (Wn τ (D i) : S R) :=
  ((series_τ.pow 2).sub ((series_two.prod (series_two.sub series_τ)).prod (series_D i))).add
    ((series_D i).pow 2)

theorem series_w₂ (i : Fin 3) : Series 0 ((w : S R)^2 * invD i) := by
  rw [sq,w,invD,v_mul,v_mul]
  apply series_v
  fin_cases i <;> decide

theorem series_H (p e : R) (i : Fin 3) : Series 0 (Hface p e i) :=
  series_one.add ((series_w₂ i).prod
    ((((series_two.prod (series_scalar p)).add (series_eight.prod (series_scalar e))).prod
      (series_one.sub series_τ)).add
      (((series_scalar p).add (series_two.prod (series_scalar e))).prod (series_W i))))

theorem series_U (e g b : R) (i : Fin 3) :
    Series (if i = 0 then (-1 : ℤ) else 1) (Uface e g b i) := by
  let a : ℤ := if i = 0 then -1 else 1
  have h₂ : Series a ((w:S R)^2*invD i) := by
    rw [sq,w,invD,v_mul,v_mul]
    apply series_v
    unfold a
    fin_cases i <;> decide
  have h₁ : Series a ((w:S R)*τ*invD i) := by
    rw [w,τ,invD,v_mul,v_mul]
    apply series_v
    unfold a
    fin_cases i <;> decide
  have hw : Series a (w:S R) := series_w.weaken (by unfold a; split <;> decide)
  exact (h₂.mul (((series_two.prod (series_scalar g)).prod (series_one.sub series_τ)).sub
    ((series_scalar e).prod (series_W i))) (le_of_eq (add_zero a).symm)).add
    ((h₁.sub hw).mul (series_scalar b) (le_of_eq (add_zero a).symm))

theorem series_diag (i j : Fin 3) : Series 0 (diag R i j) :=
  (((series_D i).prod (series_w₂ j)).add ((series_D j).prod (series_w₂ i))).sub
    (series_two.prod ((series_w.weaken (by decide : (0:ℤ) ≤ 1)).pow 2))

theorem series_diag₁₂ : Series 2 (diag R 1 2) := by
  have h (i : Fin 3) (hi : i ≠ 0) : Series 2 ((w:S R)^2*invD i) := by
    rw [sq,w,invD,v_mul,v_mul]
    apply series_v
    fin_cases i <;> first | contradiction | decide
  have hw : Series 2 ((w:S R)^2) := by rw [sq]; exact series_w.mul series_w (by decide)
  exact (((series_D 1).mul (h 2 (by decide)) (by decide : (2:ℤ) ≤ 0+2)).add
    ((series_D 2).mul (h 1 (by decide)) (by decide))).sub (series_two.mul hw (by decide))

theorem series_core (p e g b : R) :
    Series 0 (core (Hface p e) (Uface e g b)) := by
  have h := series_H p e
  have u₀ : Series (-1) (Uface e g b 0) := series_U e g b 0
  have u₁ : Series 1 (Uface e g b 1) := series_U e g b 1
  have u₂ : Series 1 (Uface e g b 2) := series_U e g b 2
  have he : Series 0 (Hface p e 0 * Uface e g b 1 * Uface e g b 2) :=
    ((h 0).mul u₁ (by decide : (0:ℤ) ≤ 0+1)).mul u₂ (by decide)
  have hf : Series 0 (Hface p e 1 * Uface e g b 2 * Uface e g b 0) :=
    ((h 1).mul u₂ (by decide : (1:ℤ) ≤ 0+1)).mul u₀ (by decide)
  have hg : Series 0 (Hface p e 2 * Uface e g b 0 * Uface e g b 1) :=
    ((h 2).mul u₀ (by decide : (-1:ℤ) ≤ 0+(-1))).mul u₁ (by decide)
  have hh : Series 0 (2 * Uface e g b 0 * Uface e g b 1 * Uface e g b 2) :=
    ((series_two.mul u₀ (by decide : (-1:ℤ) ≤ 0+(-1))).mul u₁
      (by decide : (0:ℤ) ≤ -1+1)).mul u₂ (by decide)
  exact ((((h 0).prod (h 1)).prod (h 2)).sub ((he.add hf).add hg)).sub hh

theorem series_symbol (p e g b : R) : Series 0 (symbol 0 0 0 p e g b) := by
  have h := series_H p e
  have u₀ : Series (-1) (Uface e g b 0) := series_U e g b 0
  have u₁ : Series 1 (Uface e g b 1) := series_U e g b 1
  have u₂ : Series 1 (Uface e g b 2) := series_U e g b 2
  have h₀ := ((h 0).weaken (by decide : (-1:ℤ) ≤ 0)).add u₀
  have h₁ := (h 1).add (u₁.weaken (by decide))
  have h₂ := (h 2).add (u₂.weaken (by decide))
  rw [symbol_face]
  exact (series_core p e g b).sub ((series_scalar e).prod
    ((((series_diag 0 1).prod h₂).add (series_diag₁₂.mul h₀ (by decide))).add
      ((series_diag 2 0).prod h₁)))

end Balance

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- On the specialized symbol, one-axis support obeys w+2d₁ ≥ 0,
even before counting the power of τ in the augmented weight. -/
theorem balanced_log (p e g b : R) (m : ℕ) (i : Ix)
    (hi : i ∈ (coeff m (logOf (symbol 0 0 0 p e g b))).coeff.support) :
    0 ≤ i.1+2*i.2.2.1 :=
  (Balance.series_symbol p e g b).log (symbol_const _ _ _ _ _ _ _) m i hi

end Turns.ReversalMoment.Cone
