import Turns.ReversalFirstSmallEval

/-! # Lifting a short integer equality to any commutative ring -/

noncomputable section
namespace Turns.Reversal.Shared.Packing.Short
open Ux (Mon)

variable {R S : Type*} [CommRing R] [CommRing S]

def evaluate (x r b j : R) (k : ℕ) (p : List Mon) : R :=
  (p.map (fun m => (m.c:R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum

theorem map_evaluate (f : R →+* S) (x r b j : R) (k : ℕ) (p : List Mon) :
    f (evaluate x r b j k p) = evaluate (f x) (f r) (f b) (f j) k p := by
  simp only [evaluate, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_pow, map_intCast]

theorem good_list (x r b j : R) (k : ℕ) (p : List Mon) (h : p.all (shape k) = true) :
    ∃ v : ℤ, Good x r b j (2*k+4 : ℕ) (mass p) v (evaluate x r b j k p) := by
  induction p with
  | nil =>
    refine ⟨0,?_⟩
    rw [evaluate,mass,List.map_nil,List.map_nil,List.sum_nil,List.sum_nil]
    exact .zero _ _ le_rfl
  | cons m p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hm,hp⟩ := h
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hm
    have hz := Good.mono (x:=x) (r:=r) (b:=b) (j:=j) (d:=((2*k+4:ℕ):ℤ))
      m.e m.r (edeg k m) m.i m.c (by omega) (by omega) (by omega) (by omega) le_rfl
    obtain ⟨v,hv⟩ := ih hp
    exact ⟨_, by simpa only [evaluate, mass, List.map_cons, List.sum_cons, mul_assoc] using hz.add hv⟩

theorem sample_eq (q w k : ℕ) :
    sample q w k =
    evaluate (radix w) (radix w ^ q) (radix w ^ (q^2)) (radix w ^ (q^3)) k (Ub.raw k) := by
  rw [sample,evaluate]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [shift_eq, Int.cast_id, idx, pow_add, pow_add, pow_add,
    pow_mul, pow_mul, pow_mul, mul_comm _ m.c]
  simp only [radix, mul_assoc]

def IntegerRow (q w k : ℕ) : Prop := shapeOK q w k = true ∧ check q w k = true

theorem row_eq {q w k : ℕ} (hk : k ≤ 16) (hs : shapeOK q w k = true) (hc : check q w k = true)
    (x r b j : R) :
    val 1 x r b (j+2*b*r) (2*k+4) = ((Ub.raw k).map (fun m =>
      (m.c:R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  let x' := (radix w,x)
  let r' := (radix w ^ q,r)
  let b' := (radix w ^ (q^2),b)
  let j' := (radix w ^ (q^3),j)
  have ht := good_exact x' r' b' j' (2*k+4)
  obtain ⟨_,hj⟩ := good_list x' r' b' j' k _ hs.1.1
  let u : ℤ × R := val 1 x' r' b' (j'+2*b'*r') (2*k+4) - evaluate x' r' b' j' k (Ub.raw k)
  have hz : u.1 = 0 := by
    change RingHom.fst ℤ R u = 0
    unfold u
    rw [map_sub, map_evaluate, map_val, map_one, map_add, map_mul,
      map_mul, map_ofNat, sub_eq_zero]
    rw [check, beq_iff_eq, rootSym_eq q w k hk, sample_eq] at hc
    exact hc
  have he : u.2 = 0 :=
    exact_zero (q:=q) (w:=w) (ht.sub hj) (by exact_mod_cast hs.1.2) hs.2 rfl rfl rfl rfl hz
  change RingHom.snd ℤ R u = 0 at he
  unfold u at he
  rw [map_sub, map_evaluate, map_val, map_one, map_add, map_mul,
    map_mul, map_ofNat, sub_eq_zero] at he
  exact he

end Turns.Reversal.Shared.Packing.Short
