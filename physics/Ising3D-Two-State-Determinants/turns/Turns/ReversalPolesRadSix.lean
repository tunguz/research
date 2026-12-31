import Turns.ReversalPolesRad

/-!
# Six generators suffice for the nonzero chart

The eleven published equations generate the same ideal as equations
1, 5, 6, 8, 9 and the difference between equations 3 and 4, in paper
numbering. Explicit linear combinations below witness this over the prime
field. Pulling an arbitrary ideal back by the third Frobenius iterate
transfers the identities to 27th powers, without assuming reducedness.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad

def six : Base := [q0, q4, q5, q7, q8, q2 ++ neg q3]

private def recover0 : Cofactors := [
  (0, [term 0 0 0 0 0 1])]

private theorem lift0 {J : Ideal Poly} (h : Valid J six) : ev q0 ∈ J := by
  have hc : agree q0 (comb six recover0) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover1 : Cofactors := [
  (1, [term 0 0 1 0 0 2, term 1 0 0 0 1 2]),
  (2, [term 0 0 0 0 0 1, term 1 0 0 0 0 1, term 0 0 0 0 1 1, term 0 1 0 0 1 1, term 0 0 0 0 2 2]),
  (3, [term 0 1 0 0 0 2, term 0 0 1 0 0 1]),
  (4, [term 0 1 0 0 0 2, term 0 0 1 0 0 1]),
  (5, [term 0 0 0 0 0 2, term 1 0 0 0 0 1, term 0 1 0 0 0 1, term 0 0 0 0 2 2])]

private theorem lift1 {J : Ideal Poly} (h : Valid J six) : ev q1 ∈ J := by
  have hc : agree q1 (comb six recover1) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover2 : Cofactors := [
  (1, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 0 0 0 1 1, term 0 0 0 0 2 2]),
  (2, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 1 0 0 0 1, term 0 0 0 0 2 2]),
  (3, [term 0 1 0 0 0 1, term 0 0 1 0 0 1]),
  (4, [term 0 1 0 0 0 1, term 0 0 1 0 0 2]),
  (5, [term 0 0 0 0 1 1, term 0 0 0 0 2 2])]

private theorem lift2 {J : Ideal Poly} (h : Valid J six) : ev q2 ∈ J := by
  have hc : agree q2 (comb six recover2) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover3 : Cofactors := [
  (1, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 0 0 0 1 1, term 0 0 0 0 2 2]),
  (2, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 1 0 0 0 1, term 0 0 0 0 2 2]),
  (3, [term 0 1 0 0 0 1, term 0 0 1 0 0 1]),
  (4, [term 0 1 0 0 0 1, term 0 0 1 0 0 2]),
  (5, [term 0 0 0 0 0 2, term 0 0 0 0 1 1, term 0 0 0 0 2 2])]

private theorem lift3 {J : Ideal Poly} (h : Valid J six) : ev q3 ∈ J := by
  have hc : agree q3 (comb six recover3) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover4 : Cofactors := [
  (1, [term 0 0 0 0 0 1])]

private theorem lift4 {J : Ideal Poly} (h : Valid J six) : ev q4 ∈ J := by
  have hc : agree q4 (comb six recover4) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover5 : Cofactors := [
  (2, [term 0 0 0 0 0 1])]

private theorem lift5 {J : Ideal Poly} (h : Valid J six) : ev q5 ∈ J := by
  have hc : agree q5 (comb six recover5) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover6 : Cofactors := [
  (1, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 0 1 0 0 1, term 0 0 0 0 1 2, term 1 0 0 0 1 2, term 0 0 1 0 1 1, term 1 0 0 0 2 1]),
  (2, [term 0 0 0 0 0 1, term 1 0 0 0 0 1, term 0 1 0 0 0 1, term 0 0 1 0 0 1, term 0 0 0 0 1 1, term 1 0 0 0 1 2, term 0 1 0 0 1 1, term 0 0 0 0 2 1, term 0 1 0 0 2 2, term 0 0 0 0 3 1]),
  (3, [term 0 0 0 0 0 1, term 0 1 0 0 0 2, term 0 0 1 0 0 1, term 0 1 0 0 1 1, term 0 0 1 0 1 2]),
  (4, [term 0 1 0 0 0 2, term 0 0 1 0 0 1, term 0 1 0 0 1 1, term 0 0 1 0 1 2]),
  (5, [term 0 0 0 0 0 1, term 1 0 0 0 0 1, term 0 1 0 0 0 2, term 0 0 0 0 1 2, term 1 0 0 0 1 2, term 0 1 0 0 1 2, term 0 0 0 0 2 2, term 0 0 0 0 3 1])]

private theorem lift6 {J : Ideal Poly} (h : Valid J six) : ev q6 ∈ J := by
  have hc : agree q6 (comb six recover6) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover7 : Cofactors := [
  (3, [term 0 0 0 0 0 1])]

private theorem lift7 {J : Ideal Poly} (h : Valid J six) : ev q7 ∈ J := by
  have hc : agree q7 (comb six recover7) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover8 : Cofactors := [
  (4, [term 0 0 0 0 0 1])]

private theorem lift8 {J : Ideal Poly} (h : Valid J six) : ev q8 ∈ J := by
  have hc : agree q8 (comb six recover8) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover9 : Cofactors := [
  (1, [term 0 0 0 0 0 2, term 1 0 0 0 0 1, term 0 0 1 0 0 2, term 0 0 0 0 1 1, term 1 0 0 0 1 1, term 0 0 1 0 1 2, term 0 0 0 0 2 2, term 1 0 0 0 2 2]),
  (2, [term 0 0 0 0 0 1, term 1 0 0 0 0 2, term 0 1 0 0 0 2, term 0 0 1 0 0 2, term 0 0 0 0 1 2, term 1 0 0 0 1 1, term 0 1 0 0 1 2, term 0 1 0 0 2 1, term 0 0 0 0 3 2]),
  (3, [term 0 1 0 0 0 2, term 0 0 0 0 1 2, term 0 1 0 0 1 2, term 0 0 1 0 1 1]),
  (4, [term 0 0 0 0 0 1, term 0 0 1 0 0 1, term 0 1 0 0 1 2, term 0 0 1 0 1 1]),
  (5, [term 1 0 0 0 0 2, term 0 1 0 0 0 1, term 0 0 0 0 1 1, term 1 0 0 0 1 1, term 0 1 0 0 1 1, term 0 0 0 0 3 2])]

private theorem lift9 {J : Ideal Poly} (h : Valid J six) : ev q9 ∈ J := by
  have hc : agree q9 (comb six recover9) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _

private def recover10 : Cofactors := [
  (1, [term 0 0 0 0 1 1, term 0 0 0 0 2 1]),
  (2, [term 0 0 0 0 0 2, term 1 0 0 0 0 1, term 0 0 0 0 2 2]),
  (3, [term 0 0 0 0 0 2, term 1 0 0 0 0 2, term 0 1 0 0 0 2, term 0 0 1 0 0 2, term 0 0 0 0 1 2]),
  (4, [term 0 0 0 0 0 1, term 0 1 0 0 0 2, term 0 0 1 0 0 1]),
  (5, [term 0 0 0 0 0 1, term 0 0 0 0 1 2, term 0 0 0 0 2 1])]

private theorem lift10 {J : Ideal Poly} (h : Valid J six) : ev q10 ∈ J := by
  have hc : agree q10 (comb six recover10) = true := by decide +kernel
  rw [ev_agree hc]
  exact comb_mem h _


def pull (J : Ideal Poly) : Ideal Poly := Ideal.comap (iterateFrobenius Poly 3 3) J

theorem pull_iff {J : Ideal Poly} {p : Poly} : p ∈ pull J ↔ p ^ 27 ∈ J := by
  rw [pull, Ideal.mem_comap, iterateFrobenius_def]
  rfl

theorem six_iff (J : Ideal Poly) : Valid (pull J) six ↔ RadicalChecks J := by
  unfold RadicalChecks
  dsimp only
  rw [← ev_q0, ← ev_q1, ← ev_q2, ← ev_q3, ← ev_q4, ← ev_q5, ← ev_q6, ← ev_q7, ← ev_q8, ← ev_q9, ← ev_q10]
  simp only [← pull_iff]
  constructor
  · intro h
    exact ⟨lift0 h, lift1 h, lift2 h, lift3 h, lift4 h, lift5 h, lift6 h, lift7 h, lift8 h, lift9 h, lift10 h⟩
  · rintro ⟨h0, _, h2, h3, h4, h5, _, h7, h8, _, _⟩ t ht
    simp only [six, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h4
    · exact h5
    · exact h7
    · exact h8
    · rw [ev_append, ev_neg, ← sub_eq_add_neg]
      exact (pull J).sub_mem h2 h3

open MvPolynomial

theorem sixth : ev (q2 ++ neg q3) = X 4 * (X 1 - X 0 - X 6) := by
  rw [ev_append, ev_neg, ev_q2, ev_q3]
  have h3 : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  linear_combination X 4 * X 6 * h3

/-- The six actual polynomials, without reference to the list encoding. -/
theorem six_powers_iff (J : Ideal Poly) : RadicalChecks J ↔
    let a : Poly := X 0
    let b : Poly := X 1
    let e : Poly := X 4
    let g : Poly := X 5
    let h : Poly := X 6
    (g + b*h + b - e)^27 ∈ J ∧
    (b^2 + b*h - e*h + e)^27 ∈ J ∧
    (a*b + b*h + b)^27 ∈ J ∧
    (b*h^2 - a^2 + a*h - b*h + e*h + b + e)^27 ∈ J ∧
    (a*h^2 - h^3 - a^2 + a*h - b*h + e*h - a - b + e + h)^27 ∈ J ∧
    (e*(b-a-h))^27 ∈ J := by
  rw [← six_iff]
  simp only [Valid, six, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, pull_iff, ev_q0, ev_q4, ev_q5, ev_q7, ev_q8, sixth]

def checkMany (G : Base) : Base → List Reduction → Bool
  | [], [] => true
  | q :: qs, c :: cs => verifyCube G q c && checkMany G qs cs
  | _, _ => false

theorem many_valid {J : Ideal Poly} {G : Base} (hG : Valid J G)
    {qs : Base} {cs : List Reduction} (hc : checkMany G qs cs = true) :
    Valid (pull J) qs := by
  induction qs generalizing cs with
  | nil => simp [Valid]
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkMany] at hc
    | cons c cs =>
      simp only [checkMany, Bool.and_eq_true] at hc
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact pull_iff.mpr (verifyCube_sound hG hc.1)
      · exact ih hc.2 t ht

theorem check_six {J : Ideal Poly} {G : Base} {ds : Rules} {cs : List Reduction}
    (hG : Valid J G) (hd : verify G ds = true) (hc : checkMany (derive G ds) six cs = true) :
    RadicalChecks J :=
  (six_iff J).mp (many_valid (derive_valid hG hd) hc)

end Turns.Reversal.Poles.Rad
