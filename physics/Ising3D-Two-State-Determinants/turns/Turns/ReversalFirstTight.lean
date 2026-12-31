import Turns.ReversalFirstSmallLift

/-!
# Tighter width bound for signed integer evaluations

For a fixed starting ray the absolute step masses on the two states,
summed over all destination rays, have rows (1, 2) and (8, 7).
The positive right eigenvector (1, 4) has eigenvalue 9. A fixed
last step has mass at most the corresponding eigenvector entry.
Consequently the diagonal sum at order n ≥ 1 has mass at most
5 · 9^(n-1), ignoring even the return condition.
-/
noncomputable section
namespace Turns.Reversal.Shared.Packing.Tight
open Walk Matrix

variable {R : Type*} [CommRing R] {x r b j : R}

private theorem signed_sum {ι : Type*} (s : Finset ι) {d : ℤ} (M : ι → ℤ)
    (p : ι → ℤ) (u : ι → R) (h : ∀ i, Good x r b j d (M i) (p i) (u i)) :
    Good x r b j d (∑ i ∈ s, M i) (∑ i ∈ s, p i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _ _ le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def cost (s t : State) : ℤ :=
  (rule (!![1,1;2,1]) (!![0,1;2,2]) (fun _ _ => !![0,0;1,1])) s.1 t.1 s.2 t.2

def weight (s : State) : ℤ := if s.2 = 0 then 1 else 4

set_option maxHeartbeats 800000 in
theorem row : ∀ s : State, ∑ t, cost s t * weight t = 9 * weight s := by
  decide +kernel

theorem cost_le : ∀ s t, cost s t ≤ weight s := by decide +kernel

private def blocks (x r b j : R) : Blocks R :=
  rule (stdA 1 x r) (stdC r) (fun _ _ => stdB r b (j + 2*b*r))

private theorem stdB_shift (r b j : R) : stdB r b (j + 2*b*r) =
      !![0,0;-j,b] := by
    rw [stdB, show 2*r*b - (j + 2*b*r) = -j by ring]

private theorem good_step (x r b j : R) (s t : State) :
    Good x r b j (1 + (s.2.val:ℤ) - t.2.val) (cost s t)
      (blocks base (base^37) (base^1369) (base^50653) s.1 t.1 s.2 t.2)
      (blocks x r b j s.1 t.1 s.2 t.2) := by
  have one : Good x r b j 0 1 1 1 := by
    simpa [code] using
      (Good.mono (x:=x) (r:=r) (b:=b) (j:=j) (d:=0) (C:=1) 0 0 0 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide))
  have go (a e k l : ℕ) (z : ℤ) (w : ℤ) {d : ℤ} (ha : a ≤ d := by decide)
      (he : e ≤ d := by decide) (hk : k ≤ d := by decide)
      (hl : 2*(l:ℤ) ≤ d := by decide) (hz : |z| ≤ w := by decide) :=
    Good.mono (x:=x) (r:=r) (b:=b) (j:=j) a e k l z ha he hk hl hz
  have gx : Good x r b j 1 1 base x := by
    simpa [code] using go 1 0 0 0 1 1 (d:=1)
  have gr : Good x r b j 1 2 (2*base^37) (2*r) := by
    simpa [code] using go 0 1 0 0 2 2 (d:=1)
  have gr2 : Good x r b j 2 2 (2*(base^37)^2) (2*r^2) := by
    rw [← pow_mul]
    simpa [code] using go 0 2 0 0 2 2 (d:=2)
  have gb : Good x r b j 1 1 (base^1369) b := by
    simpa [code] using go 0 0 1 0 1 1 (d:=1)
  have gj : Good x r b j 2 1 (base^50653) j := by
    simpa [code] using go 0 0 0 1 1 1 (d:=2)
  obtain ⟨s,a⟩ := s
  obtain ⟨t,c⟩ := t
  simp only [blocks, rule, stdB_shift, cost]
  generalize base ^ 50653 = J at gj ⊢
  split_ifs <;> fin_cases a <;> fin_cases c
  · exact one.weaken (by decide) le_rfl
  · exact one
  · exact gr2
  · exact gx
  · exact .zero _ _ (by decide)
  · exact one.neg
  · exact gr2
  · exact gr
  · exact .zero _ _ (by decide)
  · exact .zero _ _ (by decide)
  · exact gj.neg
  · exact gb

private theorem good_walk (x r b j : R) (n : ℕ) (s t : State) (d : Site) :
    Good x r b j (((n:ℤ)+1) + s.2.val - t.2.val) (weight s * 9^n)
      (walks (blocks base (base^37) (base^1369) (base^50653)) (n+1) s t d)
      (walks (blocks x r b j) (n+1) s t d) := by
  induction n generalizing s d with
  | zero =>
    simp only [walks, pow_zero, mul_one, Nat.cast_zero, zero_add]
    by_cases h : -step s.1 + d = 0
    · simpa [h] using (good_step x r b j s t).weaken le_rfl (cost_le s t)
    · simp [h]
      exact .zero _ (weight s) (by unfold weight; split <;> decide)
  | succ n ih =>
    rw [walks, walks]
    rw [show weight s * 9^(n+1) = ∑ w : State, cost s w * (weight w * 9^n)
      by simp only [← mul_assoc, ← Finset.sum_mul, row]; ring]
    apply signed_sum
    intro w
    exact ((good_step x r b j s w).mul (ih w _)).weaken (by omega) le_rfl

theorem good_exact (x r b j : R) (n : ℕ) :
    Good x r b j ((n:ℤ)+1) (5*9^n)
      (val 1 base (base^37) (base^1369) (base^50653+2*base^1369*base^37) (n+1))
      (val 1 x r b (j+2*b*r) (n+1)) := by
  have he (i : Fin 2) := good_walk x r b j n (start,i) (start,i) 0
  simp only [add_sub_cancel_right] at he
  rw [val, val, ← std_coords, ← std_coords, ← rooted_eq, ← rooted_eq, trace_fin_two, trace_fin_two]
  rw [show (5:ℤ) * 9^n = weight (start,0)*9^n + weight (start,1)*9^n by
      rw [← add_mul]; rfl]
  exact ((he 0).add (he 1))

open Short

def shapeOK9 (q w k : ℕ) : Bool :=
  (Ub.raw k).all (Short.shape k) && decide (2*k+4 < q) &&
    decide ((5:ℤ)*9^(2*k+3) + mass (Ub.raw k) < radix w)

theorem row_eq {q w k : ℕ} (hk : k ≤ 16) (hs : shapeOK9 q w k = true) (hc : check q w k = true)
    (x r b j : R) :
    val 1 x r b (j+2*b*r) (2*k+4) = ((Ub.raw k).map (fun m =>
      (m.c:R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum := by
  simp only [shapeOK9, Bool.and_eq_true, decide_eq_true_eq] at hs
  let x' := (radix w,x)
  let r' := (radix w ^ q,r)
  let b' := (radix w ^ (q^2),b)
  let j' := (radix w ^ (q^3),j)
  have ht := good_exact x' r' b' j' (2*k+3)
  rw [show ((2*k+3:ℕ):ℤ)+1 = ((2*k+4:ℕ):ℤ) by omega] at ht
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

end Turns.Reversal.Shared.Packing.Tight
