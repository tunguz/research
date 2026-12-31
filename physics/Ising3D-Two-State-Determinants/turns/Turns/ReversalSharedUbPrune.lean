import Turns.ReversalSharedUbLinear

/-!
# Pruning the support of a tropical equation

The same index checks inclusion of the retained support and uniqueness in the
original row. Its key only chooses a search path. Equality is checked on all
coordinates, including in the event of a key collision.
-/
namespace Turns.Reversal.Ub.Trop

private inductive Index where
  | empty
  | node (v : Lin) (l r : Index)

-- A different multiplier from the one in `collect` prevents the collector's
-- tree traversal order from producing deep search paths in this index.
private def indexKey (m : Lin) : ℕ :=
  let code := m.d.natAbs + 64 * (m.t.natAbs + 64 * (m.r.natAbs + 64 * (m.j.natAbs +
    64 * (m.g.natAbs + 64 * (m.f.natAbs + 64 * m.y.natAbs)))))
  (code * 0x94D049BB133111EB) % 18446744073709551616

private noncomputable def addForm (u : Lin) : Index → Index :=
  Index.rec (.node u .empty .empty) (fun v l r il ir =>
    bif Nat.blt (indexKey u) (indexKey v) then .node v il r else .node v l ir)

private noncomputable def hasForm (u : Lin) : Index → Bool :=
  Index.rec false (fun v _ _ il ir =>
    bif Nat.blt (indexKey u) (indexKey v) then il
    else (Nat.beq (indexKey u) (indexKey v) && decide (u = v)) || ir)

private theorem hasForm_node (u v : Lin) (l r : Index) :
    hasForm u (.node v l r) = true ↔
      (bif Nat.blt (indexKey u) (indexKey v) then hasForm u l else hasForm u r) = true ∨
      u = v := by
  change (bif Nat.blt (indexKey u) (indexKey v) then hasForm u l
    else (Nat.beq (indexKey u) (indexKey v) && decide (u = v)) || hasForm u r) = true ↔ _
  by_cases h : u = v
  · subst u
    simp [Nat.blt]
  · cases Nat.blt (indexKey u) (indexKey v) <;> simp [h]

private theorem hasForm_addForm (u v : Lin) (t : Index) :
    hasForm u (addForm v t) = true ↔ hasForm u t = true ∨ u = v := by
  induction t with
  | empty =>
    change hasForm u (.node v .empty .empty) = true ↔ _
    rw [hasForm_node]
    cases Nat.blt (indexKey u) (indexKey v) <;> rfl
  | node w l r il ir =>
    change hasForm u (bif Nat.blt (indexKey v) (indexKey w) then
      .node w (addForm v l) r else .node w l (addForm v r)) = true ↔ _
    by_cases he : u = v
    · subst v
      cases h : Nat.blt (indexKey u) (indexKey w) <;>
        simp [hasForm_node, h, il, ir]
    · cases hv : Nat.blt (indexKey v) (indexKey w) <;>
        cases hu : Nat.blt (indexKey u) (indexKey w) <;>
        simp [hasForm_node, hu, il, ir, he]

private noncomputable def indexForms : List Lin → Index :=
  List.rec .empty fun u _ t => addForm u t

private theorem hasForm_indexForms (u : Lin) (l : List Lin) :
    hasForm u (indexForms l) = true ↔ u ∈ l := by
  induction l with
  | nil => simp [indexForms, hasForm]
  | cons v l ih =>
    change hasForm u (addForm v (indexForms l)) = true ↔ _
    rw [hasForm_addForm, ih, List.mem_cons, or_comm]

/-- Test distinctness of all the linear forms in a row. -/
noncomputable def unique : List Lin → Bool :=
  List.rec true (fun m l b => !hasForm m (indexForms l) && b)

theorem unique_nodup {l : List Lin} (h : unique l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons m l ih =>
    change (!hasForm m (indexForms l) && unique l) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hm =>
      Bool.false_ne_true (h.1.symm.trans ((hasForm_indexForms m l).mpr hm)), ih h.2⟩

private def leCoord (a b : ℤ) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.ble x y
  | _, _ => decide (a ≤ b)

private theorem leCoord_spec {a b : ℤ} (h : leCoord a b = true) : a ≤ b := by
  cases a <;> cases b <;> simp [leCoord, Nat.ble_eq] at h ⊢ <;> exact h

private def covers (m n : Lin) : Bool :=
  leCoord m.j n.j && leCoord m.r n.r && leCoord m.t n.t &&
  leCoord m.d n.d && leCoord m.g n.g && decide (m.f = n.f) && decide (m.y = n.y)

private theorem covers_eval {p : Pt} (hp : Pos p) {m n : Lin} (h : covers m n = true) :
    m = n ∨ m.eval p < n.eval p := by
  obtain ⟨pd,pt,pr,pj,pg⟩ := hp
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hj,hr⟩,ht⟩,hd⟩,hg⟩,hf⟩,hy⟩ := h
  have wd := ((mul_le_mul_iff_left₀ pd).mpr (Int.cast_le.mpr (leCoord_spec hd)))
  have wt := ((mul_le_mul_iff_left₀ pt).mpr (Int.cast_le.mpr (leCoord_spec ht)))
  have wr := ((mul_le_mul_iff_left₀ pr).mpr (Int.cast_le.mpr (leCoord_spec hr)))
  have wj := ((mul_le_mul_iff_left₀ pj).mpr (Int.cast_le.mpr (leCoord_spec hj)))
  have wg := ((mul_le_mul_iff_left₀ pg).mpr (Int.cast_le.mpr (leCoord_spec hg)))
  apply or_iff_not_imp_right.mpr
  unfold Lin.eval
  rw [hf, hy]
  intro he
  have de : m.d = n.d := Int.cast_injective (α := ℝ) ((mul_left_inj' pd.ne').mp (by linarith))
  have te : m.t = n.t := Int.cast_injective (α := ℝ) ((mul_left_inj' pt.ne').mp (by linarith))
  have re : m.r = n.r := Int.cast_injective (α := ℝ) ((mul_left_inj' pr.ne').mp (by linarith))
  have je : m.j = n.j := Int.cast_injective (α := ℝ) ((mul_left_inj' pj.ne').mp (by linarith))
  have ge : m.g = n.g := Int.cast_injective (α := ℝ) ((mul_left_inj' pg.ne').mp (by linarith))
  cases m
  cases n
  congr 1

/-- Each retained form occurs in the original row. Each original form either
survives or has a strictly smaller retained form at every positive point. -/
noncomputable def pruneOK (a b : List Lin) : Bool :=
  (b.all fun m => hasForm m (indexForms a)) && (a.all fun n => b.any fun m => covers m n)

theorem pruned {p : Pt} (hp : Pos p) {a b : List Lin} (h : pruneOK a b = true)
    (ha : Balanced p a) : Balanced p b := by
  rw [pruneOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  intro m hm
  obtain ⟨n,hn,hne,hval⟩ := ha m ((hasForm_indexForms m a).mp (h.1 m hm))
  obtain ⟨q,hq,hcover⟩ := List.any_eq_true.mp (h.2 n hn)
  rcases covers_eval hp hcover with rfl | hlt
  · exact ⟨q,hq,hne,hval⟩
  · have hqm := hlt.trans_le hval
    exact ⟨q,hq, fun he => hqm.ne (congrArg (·.eval p) he), hqm.le⟩

end Turns.Reversal.Ub.Trop
