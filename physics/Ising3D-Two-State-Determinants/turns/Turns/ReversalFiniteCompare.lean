import Turns.ReversalFiniteBlocks

/-! # Exact addition and comparison of packed ternary tables

Unlike a product check, a comparison imposes no condition on support.
It suffices to verify the 32-bit lanes and to bound the total mass of
the unsigned inputs. The second list is added twice to the first one.
-/

noncomputable section
namespace Turns.Reversal.Conv
open Polynomial

private theorem ok_zero (w : ℕ) (t : Tree Row) (h : (t.map (eval 4294967296)).ok = true)
    (hb : t.fold (fun _ p => p.eval 1) < 4294967296) :
    t.fold (fun k p => decode w k p) = 0 := by
  induction t with
  | leaf => rfl
  | node k p l r hl hr =>
    change (clear (p.eval 4294967296) && (l.map (eval 4294967296)).ok &&
      (r.map (eval 4294967296)).ok) = true at h
    simp only [Bool.and_eq_true] at h
    have hd : decode w k p = 0 := by
      rw [clear_unpack h.1.1 (by rw [Tree.fold] at hb; omega), decode_three]
    rw [Tree.fold] at hb
    rw [Tree.fold, hd, hl h.1.2 (by omega), hr h.2 (by omega)]
    simp

private def fill {R : Type} [Add R] (f : ℕ → R) (t : Tree R) : Input → Tree R :=
  List.rec t (fun u _ z => z.put u.1 (f u.2))

private def group {R : Type} [Add R] (f : ℕ → R) : List Input → Tree R :=
  List.rec Tree.leaf (fun l _ z => fill f z l)

private theorem fill_map (t : Tree Row) (a : Input)
    (h : ∀ x ∈ a, Pack.check 64 2 x.2 = true) :
    (fill Pack.unpack t a).map (eval 4294967296) = fill id (t.map (eval 4294967296)) a := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    change ((fill Pack.unpack t l).put x.1 (Pack.unpack x.2)).map _ =
      (fill id (t.map (eval 4294967296)) l).put x.1 x.2
    rw [Tree.map_put _ (fun _ _ => eval_add), Pack.unpack_eval
      (Pack.check_size (by decide : 2 < 32) (h x (by simp))),
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

private theorem group_map (a : List Input)
    (h : ∀ l ∈ a, ∀ x ∈ l, Pack.check 64 2 x.2 = true) :
    (group Pack.unpack a).map (eval 4294967296) = group id a := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    change (fill Pack.unpack (group Pack.unpack l) x).map _ = fill id (group id l) x
    rw [fill_map _ _ (h x (by simp)), ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

private theorem fill_fold {S : Type} [AddCommMonoid S] (f : ℕ → Row → S)
    (hf : ∀ j x y, f j (x+y) = f j x + f j y) (t : Tree Row) (a : Input) :
    (fill Pack.unpack t a).fold f =
      (a.map (fun u => f u.1 (Pack.unpack u.2))).sum + t.fold f := by
  induction a with
  | nil => simp [fill]
  | cons x l ih =>
    change ((fill Pack.unpack t l).put x.1 (Pack.unpack x.2)).fold _ = _
    rw [Tree.fold_put _ hf, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem group_fold {S : Type} [AddCommMonoid S] (f : ℕ → Row → S)
    (hf : ∀ j x y, f j (x+y) = f j x + f j y) (a : List Input) :
    (group Pack.unpack a).fold f =
      (a.map (fun l => (l.map (fun u => f u.1 (Pack.unpack u.2))).sum)).sum := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    change (fill Pack.unpack (group Pack.unpack l) x).fold _ = _
    rw [fill_fold _ hf, ih, List.map_cons, List.sum_cons]

private def zero (a : List Input) : Bool :=
  a.all (fun l => l.all fun u => Pack.check 64 2 u.2) &&
    (a.map fun l => (l.map fun u => u.2 % 4294967295).sum).sum < 4294967296 &&
    (group id a).ok

private theorem zero_eval (w : ℕ) {a : List Input} (h : zero a = true) :
    evaluate w a.flatten = 0 := by
  simp only [zero, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hm : ∀ l ∈ a, (l.map (fun u => (Pack.unpack u.2).eval 1)).sum =
      (l.map fun u => u.2 % 4294967295).sum := by
    intro l hl
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun u hu =>
      Pack.unpack_eval_one (Pack.check_size (by decide : 2 < 32) (h.1.1 l hl u hu))
        (fun i => Nat.le_of_lt_succ (Pack.check_bound (by decide : 2 < 32) (h.1.1 l hl u hu) i))
  have hb : (group Pack.unpack a).fold (fun _ p => p.eval 1) < 4294967296 := by
    rw [group_fold _ (fun _ _ _ => eval_add), List.map_congr_left hm]
    exact h.1.2
  have hz := ok_zero w _ (by rw [group_map a h.1.1]; exact h.2) hb
  rw [group_fold _ (fun _ _ _ => map_add _ _ _)] at hz
  rw [evaluate, List.map_flatten, List.sum_flatten, List.map_map]
  exact hz

def compare (_w : ℕ) (a b : List Input) : Bool := zero (a ++ b ++ b)

theorem compare_sound {w : ℕ} {a b : List Input} (h : compare w a b = true) :
    evaluate w a.flatten = evaluate w b.flatten := by
  have hz := zero_eval w h
  simp only [evaluate, List.flatten_append, List.map_append, List.sum_append] at hz ⊢
  have h3 : (3 : Poly) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (MvPolynomial.C : ZMod 3 →+* Poly)
      (show (3 : ZMod 3) = 0 by decide)
  have ht (x : Poly) : x + x + x = 0 := by
    rw [← two_mul, ← add_one_mul, show (2 : Poly) + 1 = 3 by norm_num, h3, zero_mul]
  exact add_right_cancel (add_right_cancel (hz.trans (ht _).symm))

end Turns.Reversal.Conv
