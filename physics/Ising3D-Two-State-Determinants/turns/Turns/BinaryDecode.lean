import Turns.BinarySupport
import Turns.Binary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Reading Laurent powers from packed binary walks

Compress displacement `(x,y,z)` to `x + b*y + c*z` and add `c` per step
to make all shifts nonnegative. Compression can identify different sites.
We first recover the sum over each fiber. To read the derivative, only the
fiber containing zero after the closing step needs to be a singleton.
-/

noncomputable section
namespace Turns.Binary

open AddMonoidAlgebra

def signedBit (v : ℕ) (p : ℤ) : ZMod 2 :=
  if p < 0 then 0 else bit v p.toNat

private lemma signedBit_xor (v w : ℕ) (p : ℤ) :
    signedBit (v ^^^ w) p = signedBit v p + signedBit w p := by
  by_cases h : p < 0 <;> simp [signedBit, h, bit_xor]

private lemma signedBit_shift (v s : ℕ) (p : ℤ) :
    signedBit (v <<< s) p = signedBit v (p - s) := by
  by_cases h : p < 0
  · simp [signedBit, h, show p - (s : ℤ) < 0 by omega]
  by_cases hs : p < s
  · simp [signedBit, h, show p - (s : ℤ) < 0 by omega, bit, Nat.testBit_shiftLeft,
      show ¬p.toNat ≥ s by omega]
  simp [signedBit, h, show ¬p - (s : ℤ) < 0 by omega, bit, Nat.testBit_shiftLeft,
    show p.toNat ≥ s by omega, show (p - (s : ℤ)).toNat = p.toNat - s by omega]

private lemma signedBit_zero (p : ℤ) : signedBit 0 p = 0 := by
  simp [signedBit, bit]

private lemma signedBit_one (p : ℤ) : signedBit 1 p = if p = 0 then 1 else 0 := by
  by_cases h : p < 0
  · simp [signedBit, h, show p ≠ 0 by omega]
  have hbit : Nat.testBit 1 p.toNat = decide (0 = p.toNat) := Nat.testBit_two_pow (n:=0)
  simp [signedBit, h, bit, hbit, show 0 = p.toNat ↔ p = 0 by omega]

private lemma bit_fold (f : ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) (p : ℤ) :
    signedBit ((List.range n).foldl (fun r i => if f i then r ^^^ g i else r) 0) p =
      ∑ i ∈ Finset.range n, if f i then signedBit (g i) p else 0 := by
  induction n with
  | zero => simp [signedBit_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    cases h : f n <;> simp [h, signedBit_xor, ih]

def compress (b c : ℕ) (x : Site) : ℤ := x 0 + b * x 1 + c * x 2

private lemma compress_add (b c : ℕ) (x y : Site) :
    compress b c (x + y) = compress b c x + compress b c y := by
  simp only [compress, Pi.add_apply]
  ring

private lemma compress_direction (b c : ℕ) (hb : 1 ≤ b) (hc : b ≤ c)
    (u : ℕ) (hu : u < 6) :
    compress b c (direction u) + c = Packed.shift b c u := by
  suffices ∀ k : Fin 6, compress b c (direction k.val) + c = Packed.shift b c k.val from
    this ⟨u, hu⟩
  intro k
  fin_cases k <;> simp [compress, direction, Packed.shift] <;> omega

/-- Sum of all Laurent coefficients over a fiber of the compression. -/
def fiber (b c : ℕ) (p : ℤ) : Laurent →+ ZMod 2 :=
  liftNC (.id _) fun x => if compress b c x.toAdd = p then 1 else 0

private lemma fiber_single (b c : ℕ) (p : ℤ) (x : Site) (a : ZMod 2) :
    fiber b c p (single x a) = if compress b c x = p then a else 0 := by
  simp [fiber, liftNC_single, mul_ite]

private lemma fiber_mul_single (b c : ℕ) (p : ℤ) (x : Site) (a : ZMod 2) (f : Laurent) :
    fiber b c p (f * single x a) = fiber b c (p - compress b c x) f * a := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add, hf, hg, map_add, add_mul]
  | single y r =>
    rw [single_mul_single, fiber_single, fiber_single, compress_add]
    simp [ite_mul, eq_sub_iff_add_eq]

/-- The powers of the Laurent matrix agree with the bit recurrence on every
fiber, including when distinct displacements collide. -/
theorem walks_fiber (b c : ℕ) (hb : 1 ≤ b) (hc : b ≤ c) (block : ℕ → ℕ)
    (n : ℕ) (start s : Fin 12) (p : ℤ) :
    signedBit (Packed.walks b c block start.val n s.val) (p + c * (n : ℤ)) =
      fiber b c p ((symbol block ^ n) start s) := by
  induction n generalizing s p with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Packed.walks]
    by_cases h : start = s
    · subst s
      simp [AddMonoidAlgebra.one_def, fiber_single, signedBit_one, compress, eq_comm]
    · simp [h, show s.val ≠ start.val by exact fun he => h (Fin.ext he.symm), signedBit_zero]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum, Packed.walks, Packed.step]
    rw [bit_fold (fun i => Packed.edge block i s.val)
        (fun i => Packed.walks b c block start.val n i <<< Packed.shift b c (i / 2)),
      Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symbol, Matrix.of_apply, fiber_mul_single]
    by_cases h : Packed.edge block i.val s.val = true
    · rw [ite_eq_left h, ite_eq_left h, mul_one, signedBit_shift]
      have he := compress_direction b c hb hc (i.val / 2) (by omega)
      rw [← he, Nat.cast_succ, show p + c * ((n : ℤ) + 1) -
        (compress b c (direction (i.val / 2)) + c) =
        p - compress b c (direction (i.val / 2)) + c * (n : ℤ) by ring]
      exact ih _ _
    · simp [h]

private lemma fiber_eq_coeff (b c : ℕ) (p : ℤ) (f : Laurent) (d : Site)
    (hp : compress b c d = p)
    (h : ∀ x : Site, f.coeff x ≠ 0 → compress b c x = p → x = d) :
    fiber b c p f = f.coeff d := by
  unfold fiber liftNC
  simp only [AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply, Finsupp.sum,
    AddMonoidHom.mulRight_apply, AddMonoidHom.id_apply,
    AddEquiv.toAddMonoidHom_eq_coe]
  change (∑ x ∈ f.coeff.support, f.coeff x * if compress b c x = p then 1 else 0) = _
  rw [Finset.sum_eq_single d]
  · simp [hp]
  · intro x hx hxd
    have hh := mt (h x (Finsupp.mem_support_iff.mp hx)) hxd
    simp [hh]
  · intro hd
    simp [Finsupp.notMem_support_iff.mp hd]

/-- On the parity class of even walks of length at most `N`, only the origin
has zero compressed displacement. -/
def Isolates (b c N : ℕ) : Prop :=
  ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ N → (x + y + z) % 2 = 0 →
    x + b * y + c * z = 0 → x = 0 ∧ y = 0 ∧ z = 0

private lemma closing_fiber {b c N : ℕ} (h : Isolates b c N) (block : ℕ → ℕ)
    (start s : Fin 12) (n u : ℕ) (hu : u < 6) (hn : n + 1 ≤ N) (he : (n + 1) % 2 = 0) :
    fiber b c (-compress b c (direction u)) ((symbol block ^ n) start s) =
      ((symbol block ^ n) start s).coeff (-direction u) := by
  apply fiber_eq_coeff
  · simp only [compress, Pi.neg_apply]
    ring
  intro x hx hp
  obtain ⟨hbound, hpar⟩ := add_direction_bound n x u hu (support_bound block n start s x hx)
  have hz : compress b c (x + direction u) = 0 := by rw [compress_add, hp, neg_add_cancel]
  obtain ⟨h0,h1,h2⟩ := h _ _ _ (hbound.trans hn) (by omega) hz
  apply eq_neg_of_add_eq_zero_left
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- Read a binary derivative bit as the required coefficient of an actual
Laurent matrix power. The closing step contributes the direction `u`. -/
theorem derivative_coeff {b c N : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (h : Isolates b c N)
    (block : ℕ → ℕ) (start : Fin 12) (i u a : ℕ) (hu : u < 6) (ha : a < 2)
    (hi : 2 * i + 4 ≤ N) :
    (if Packed.derivative b c block start.val (2 * i + 4) u a then (1 : ZMod 2) else 0) =
      ((symbol block ^ (2 * i + 3)) start ⟨2 * u + a, by omega⟩).coeff (-direction u) := by
  rw [← closing_fiber h _ _ _ _ _ hu hi (by omega), ← walks_fiber _ _ hb hc]
  have hshift : Packed.shift b c u ≤ c * (2 * i + 4) := by
    have htwo : c * 2 ≤ c * (2 * i + 4) := Nat.mul_le_mul_left c (by omega)
    dsimp only [Packed.shift]
    split_ifs <;> omega
  have he : -compress b c (direction u) + c * ((2 * i + 3 : ℕ) : ℤ) =
      ((c * (2 * i + 4) - Packed.shift b c u : ℕ) : ℤ) := by
    rw [Nat.cast_sub hshift, ← compress_direction b c hb hc _ hu]
    push_cast
    ring
  rw [he]
  simp only [signedBit, Int.natCast_nonneg, not_lt_of_ge, ite_false,
    Int.toNat_natCast, bit, Packed.derivative]
  rfl

end Turns.Binary
