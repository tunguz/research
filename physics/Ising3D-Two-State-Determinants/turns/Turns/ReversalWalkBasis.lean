import Turns.ReversalWalkCoords
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring

/-!
# A weighted integral trace reduction for words in three 2 × 2 matrices

Duplicate adjacent letters use Cayley–Hamilton. A strict descent is swapped
by the polarized relation. In that relation only the swapped term keeps the
same length, and the sum of index times suffix length strictly decreases.

Each reduction yields two polynomials P and Q in the nine coordinates.
The trace is P + Q tr(ABC). We keep the same reduction for every matrix
triple, including singular matrices and specializations of the coefficient ring.
-/

noncomputable section
namespace Turns.Reversal

open Walk MvPolynomial

variable {R : Type*} [CommRing R]

theorem cayley (U : Mat R) :
    U * U = U.trace • U - U.det • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

theorem polarization (U V : Mat R) :
    V * U = -(U * V) + U.trace • V + V.trace • U +
      ((U * V).trace - U.trace * V.trace) • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

private abbrev Word := List (Fin 3)

private def trVar (i : Fin 3) : Poly := X ⟨i.val, by omega⟩
private def detVar (i : Fin 3) : Poly := X ⟨i.val + 3, by omega⟩
private def pairVar (i j : Fin 3) : Poly :=
  X (if i = 0 then if j = 1 then 6 else 7 else 8)
private def polarVar (i j : Fin 3) : Poly := pairVar i j - trVar i * trVar j

private def ev (A B C : Mat R) : Poly →+* R :=
  eval₂Hom (Int.castRingHom R) (coords A B C)

private theorem evX (A B C : Mat R) (i : Fin 9) :
    ev A B C (X i) = coords A B C i :=
  eval₂_X _ _ _

private theorem evTr (A B C : Mat R) (i : Fin 3) :
    ev A B C (trVar i) = (letter A B C i).trace := by
  rw [trVar, evX]
  fin_cases i <;> rfl

private theorem evDet (A B C : Mat R) (i : Fin 3) :
    ev A B C (detVar i) = (letter A B C i).det := by
  rw [detVar, evX]
  fin_cases i <;> rfl

private theorem evPair (A B C : Mat R) (i j : Fin 3) (h : i < j) :
    ev A B C (pairVar i j) = (letter A B C i * letter A B C j).trace := by
  rw [pairVar, evX]
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)

private theorem evPolar (A B C : Mat R) (i j : Fin 3) (h : i < j) :
    ev A B C (polarVar i j) = (letter A B C i * letter A B C j).trace -
      (letter A B C i).trace * (letter A B C j).trace := by
  rw [polarVar, map_sub, evPair _ _ _ _ _ h, map_mul, evTr, evTr]

private theorem trWeight (i : Fin 3) : IsWeightedHomogeneous wt (trVar i) 1 := by
  fin_cases i <;> exact isWeightedHomogeneous_X ℤ wt _

private theorem detWeight (i : Fin 3) : IsWeightedHomogeneous wt (detVar i) 2 := by
  fin_cases i <;> exact isWeightedHomogeneous_X ℤ wt _

private theorem pairWeight (i j : Fin 3) : IsWeightedHomogeneous wt (pairVar i j) 2 := by
  fin_cases i <;> fin_cases j <;> exact isWeightedHomogeneous_X ℤ wt _

private theorem polarWeight (i j : Fin 3) : IsWeightedHomogeneous wt (polarVar i j) 2 :=
  (pairWeight i j).sub ((trWeight i).mul (trWeight j))

private inductive Normal : Word → Poly → Poly → Prop
  | nil : Normal [] (MvPolynomial.C 2) 0
  | single (i) : Normal [i] (trVar i) 0
  | pair (i j) (h : i < j) : Normal [i,j] (pairVar i j) 0
  | triple : Normal [0,1,2] 0 1
  | duplicate (u v : Word) (i : Fin 3) {a b c d : Poly}
      (h₁ : Normal (u ++ i :: v) a b) (h₀ : Normal (u ++ v) c d) :
      Normal (u ++ i :: i :: v) (trVar i * a - detVar i * c) (trVar i * b - detVar i * d)
  | swap (u v : Word) (i j : Fin 3) (h : i < j) {a b c d e f g h' : Poly}
      (h₂ : Normal (u ++ i :: j :: v) a b)
      (h₁ : Normal (u ++ j :: v) c d)
      (h₁' : Normal (u ++ i :: v) e f)
      (h₀ : Normal (u ++ v) g h') :
      Normal (u ++ j :: i :: v)
        (-a + trVar i * c + trVar j * e + polarVar i j * g)
        (-b + trVar i * d + trVar j * f + polarVar i j * h')

private theorem sorted_normal (l : Word) (h : l.Pairwise (· < ·)) :
    ∃ a b, Normal l a b := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨m, t⟩⟩⟩⟩
  · exact ⟨_,_,.nil⟩
  · exact ⟨_,_,.single i⟩
  · exact ⟨_,_,.pair i j (List.pairwise_cons_cons_iff_of_trans.mp h).1⟩
  · simp only [List.pairwise_cons_cons_iff_of_trans] at h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    obtain rfl : k = 2 := by omega
    exact ⟨_,_,.triple⟩
  · simp only [List.pairwise_cons_cons_iff_of_trans] at h
    omega

private theorem descent (l : Word) (h : ¬ l.Pairwise (· < ·)) :
    ∃ (u v : Word) (i j : Fin 3), i ≤ j ∧ l = u ++ j :: i :: v := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    cases l with
    | nil => simp at h
    | cons i v =>
      by_cases hji : j < i
      · obtain ⟨u,w,x,y,hxy,he⟩ :=
          ih (fun hp => h (List.pairwise_cons_cons_iff_of_trans.mpr ⟨hji,hp⟩))
        exact ⟨j::u,w,x,y,hxy,congrArg (List.cons j) he⟩
      · exact ⟨[],v,i,j,not_lt.mp hji,rfl⟩

private def cost : Word → ℕ
  | [] => 0
  | i :: l => i.val * l.length + cost l

private theorem cost_lt (u v : Word) (i j : Fin 3) (h : i < j) :
    cost (u ++ i :: j :: v) < cost (u ++ j :: i :: v) := by
  induction u with
  | nil => simp only [List.nil_append, cost, List.length_cons, Nat.mul_succ]; omega
  | cons a u ih =>
    simp only [List.cons_append, cost, List.length_append, List.length_cons]
    omega

private theorem normal_exists (l : Word) : ∃ a b, Normal l a b := by
  by_cases hs : l.Pairwise (· < ·)
  · exact sorted_normal _ hs
  obtain ⟨u,v,i,j,h,he⟩ := descent _ hs
  rw [he]
  obtain ⟨a,b,h₀⟩ := normal_exists (u ++ v)
  obtain ⟨c,d,h₁⟩ := normal_exists (u ++ j :: v)
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨_,_,.duplicate _ _ _ h₁ h₀⟩
  obtain ⟨e,f,h₁'⟩ := normal_exists (u ++ i :: v)
  obtain ⟨g,k,h₂⟩ := normal_exists (u ++ i :: j :: v)
  exact ⟨_,_,.swap _ _ _ _ hlt h₂ h₁ h₁' h₀⟩
termination_by (l.length, cost l)
decreasing_by
  all_goals simp only [he, List.length_cons, List.length_append]
  all_goals first | exact Prod.Lex.right _ (cost_lt u v i j hlt) | apply Prod.Lex.left; omega

private theorem Normal.weight {l : Word} {a b : Poly} (h : Normal l a b) :
    IsWeightedHomogeneous wt a l.length := by
  induction h with
  | nil => exact isWeightedHomogeneous_C wt _
  | single i => exact trWeight i
  | pair i j _ => exact pairWeight i j
  | triple => exact isWeightedHomogeneous_zero ℤ wt _
  | duplicate u v i h₁ h₀ w₁ w₀ =>
    apply IsWeightedHomogeneous.sub
    · convert (trWeight i).mul w₁ using 1
      simp only [List.length_append,List.length_cons]
      omega
    · convert (detWeight i).mul w₀ using 1
      simp only [List.length_append,List.length_cons]
      omega
  | swap u v i j _ h₂ h₁ h₁' h₀ w₂ w₁ w₁' w₀ =>
    refine IsWeightedHomogeneous.add (IsWeightedHomogeneous.add
      (IsWeightedHomogeneous.add ?_ ?_) ?_) ?_
    · simpa only [List.length_append, List.length_cons] using w₂.neg
    · convert (trWeight i).mul w₁ using 1
      simp only [List.length_append,List.length_cons]
      omega
    · convert (trWeight j).mul w₁' using 1
      simp only [List.length_append,List.length_cons]
      omega
    · convert (polarWeight i j).mul w₀ using 1
      simp only [List.length_append,List.length_cons]
      omega

private theorem dupTrace (F : Fin 3 → Mat R) (u v : Word) (i : Fin 3) :
    ((u ++ i :: i :: v).map F).prod.trace =
      (F i).trace * ((u ++ i :: v).map F).prod.trace -
        (F i).det * ((u ++ v).map F).prod.trace := by
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  rw [← mul_assoc (F i) (F i), cayley]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private theorem swapTrace (F : Fin 3 → Mat R) (u v : Word) (i j : Fin 3) :
    ((u ++ j :: i :: v).map F).prod.trace =
      -((u ++ i :: j :: v).map F).prod.trace +
      (F i).trace * ((u ++ j :: v).map F).prod.trace +
      (F j).trace * ((u ++ i :: v).map F).prod.trace +
      ((F i * F j).trace - (F i).trace * (F j).trace) * ((u ++ v).map F).prod.trace := by
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  rw [← mul_assoc (F j) (F i), polarization (F i) (F j)]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, neg_mul, mul_neg,
    Matrix.trace_neg, mul_assoc]

private theorem Normal.evaluate (A B C : Mat R) {l : Word} {a b : Poly} (h : Normal l a b) :
    (l.map (letter A B C)).prod.trace = ev A B C a + ev A B C b * (A * B * C).trace := by
  induction h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.trace_one, Fintype.card_fin, map_zero,
      zero_mul, add_zero, ev, eval₂Hom_C]
    simp
  | single i =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_zero, zero_mul, add_zero, evTr]
  | pair i j h =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_zero, zero_mul, add_zero, evPair _ _ _ i j h]
  | triple =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_zero, map_one, one_mul, zero_add, mul_assoc]
    rfl
  | duplicate u v i _ _ ha hb =>
    rw [dupTrace, ha, hb]
    simp only [map_sub, map_mul, evTr, evDet]
    ring
  | swap u v i j h _ _ _ _ ha hb hc hd =>
    rw [swapTrace, ha, hb, hc, hd]
    simp only [map_add, map_mul, map_neg, evTr, evPolar _ _ _ i j h]
    ring

/-- The term of the reduced trace independent of the triple trace. -/
def p (l : List (Fin 3)) : Poly := (normal_exists l).choose

/-- The coefficient of the triple trace. -/
def q (l : List (Fin 3)) : Poly := (normal_exists l).choose_spec.choose

theorem p_homogeneous (l : List (Fin 3)) : IsWeightedHomogeneous wt (p l) l.length :=
  (normal_exists l).choose_spec.choose_spec.weight

theorem trace_word (A B C : Mat R) (l : List (Fin 3)) :
    (l.map (letter A B C)).prod.trace =
      MvPolynomial.eval₂ (Int.castRingHom R) (coords A B C) (p l) +
      MvPolynomial.eval₂ (Int.castRingHom R) (coords A B C) (q l) * (A * B * C).trace :=
  (normal_exists l).choose_spec.choose_spec.evaluate A B C

end Turns.Reversal
