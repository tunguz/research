import Turns.ReversalPolesRows

/-!
# Weighted monomials of the eight reversal coordinates

Store the exponent vector in eight five-bit fields, beginning with
the exponent of a at the least significant end. The first three
variables have weight one, and the last five have weight two.
-/

namespace Turns.Reversal.Packed

def digit (x j : ℕ) := x / 32^j % 32

noncomputable def exps (x : ℕ) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => digit x j.val)

@[simp] theorem exps_apply (x : ℕ) (j : Fin 8) :
    exps x j = digit x j.val := rfl

/-- Enumerate from the most significant digit down, appending directly
to a supplied tail. The last digit has weight one and is forced. -/
def codesAcc : List ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], n, z, acc => (z * 32 + n) :: acc
  | w::ws, n, z, acc =>
    (List.range (n / w + 1)).foldr (fun d tail =>
      codesAcc ws (n - d * w) (z * 32 + d) tail) acc

def support (n : ℕ) : List ℕ :=
  codesAcc [2,2,2,2,2,1,1] n 0 []

private def total : List ℕ → (ℕ → ℕ) → ℕ
  | [], e => e 0
  | w::ws, e => e (ws.length + 1) * w + total ws e

private theorem fold_keep (f : ℕ → List ℕ → List ℕ) (hf : ∀ d t x, x ∈ t → x ∈ f d t)
    (l acc : List ℕ) (x : ℕ) (hx : x ∈ acc) : x ∈ l.foldr f acc := by
  induction l with
  | nil => exact hx
  | cons a l ih => exact hf _ _ _ ih

private theorem codes_keep (ws : List ℕ) (n z : ℕ) (acc : List ℕ) (x : ℕ)
    (hx : x ∈ acc) : x ∈ codesAcc ws n z acc := by
  induction ws generalizing n z acc x with
  | nil => exact List.mem_cons_of_mem _ hx
  | cons w ws ih =>
    rw [codesAcc]
    exact fold_keep _ (fun _ _ _ h => ih _ _ _ _ h) _ _ _ hx

private theorem fold_find (f : ℕ → List ℕ → List ℕ) (hf : ∀ d t x, x ∈ t → x ∈ f d t)
    (l acc : List ℕ) (d : ℕ) (hd : d ∈ l) (P : ℕ → Prop)
    (h : ∀ t, ∃ x ∈ f d t, P x) : ∃ x ∈ l.foldr f acc, P x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h _
    obtain ⟨x,hx,hp⟩ := ih hd
    exact ⟨x,hf _ _ _ hx,hp⟩

private theorem codes_complete (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w)
    (e : ℕ → ℕ) (h : total ws e ≤ 30) (z : ℕ) (acc : List ℕ) :
    ∃ x ∈ codesAcc ws (total ws e) z acc,
      x / 32^(ws.length + 1) = z ∧ ∀ j ≤ ws.length, digit x j = e j := by
  induction ws generalizing z acc with
  | nil =>
    change e 0 ≤ 30 at h
    refine ⟨z * 32 + e 0,List.mem_cons_self,?_,?_⟩
    · simp only [List.length_nil, zero_add, pow_one]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
    · intro j hj
      have hj' : j = 0 := by simpa using hj
      rw [hj', digit, pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
  | cons w ws ih =>
    let d := e (ws.length + 1)
    have hw' := hw w List.mem_cons_self
    have he := Nat.mul_le_mul_left d hw'
    rw [Nat.mul_one] at he
    change d * w + total ws e ≤ 30 at h
    have hd : d < 32 := by omega
    rw [codesAcc, total]
    apply fold_find _ (fun _ _ _ h => codes_keep _ _ _ _ _ h) _ _ d
    · rw [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw']
      exact Nat.le_add_right _ _
    intro t
    rw [Nat.add_sub_cancel_left]
    obtain ⟨x,hx,hz,hj⟩ := ih (fun u hu => hw _ (List.mem_cons_of_mem w hu)) (by omega)
      (z * 32 + d) t
    refine ⟨x,hx,?_,?_⟩
    · rw [List.length_cons, pow_succ, ← Nat.div_div_eq_div_mul, hz, Nat.add_comm,
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hd, zero_add]
    · intro j hj'
      rw [List.length_cons] at hj'
      rcases Nat.eq_or_lt_of_le hj' with rfl | hj'
      · rw [digit, hz, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
      · exact hj j (by omega)

private theorem total_eq (d : Fin 8 →₀ ℕ) :
    total [2,2,2,2,2,1,1] (fun i => d (Fin.ofNat 8 i)) = Finsupp.weight Poles.weight d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, total, smul_eq_mul,
    List.length_cons, List.length_nil]
  change d 7 * 2 + (d 6 * 2 + (d 5 * 2 + (d 4 * 2 + (d 3 * 2 + (d 2 * 1 +
    (d 1 * 1 + d 0)))))) =
    d 0 * 1 + (d 1 * 1 + (d 2 * 1 + (d 3 * 2 + (d 4 * 2 + (d 5 * 2 +
      (d 6 * 2 + (d 7 * 2 + 0)))))))
  omega

theorem support_complete {f : Poles.Poly} {n : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous Poles.weight f n) (hn : n ≤ 30) :
    f.support ⊆ (support n).toFinset.image exps := by
  intro d hd
  have h := (total_eq d).trans (hf (MvPolynomial.mem_support_iff.mp hd))
  have hw : ∀ w ∈ ([2,2,2,2,2,1,1] : List ℕ), 0 < w := by decide
  obtain ⟨x,hx,_,hj⟩ := codes_complete _ hw (fun i => d (Fin.ofNat 8 i)) (h ▸ hn) 0 []
  rw [h] at hx
  refine Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,?_⟩
  ext j
  change digit x j.val = _
  simpa using hj j.val (by simpa using Nat.le_of_lt_succ j.isLt)

end Turns.Reversal.Packed
