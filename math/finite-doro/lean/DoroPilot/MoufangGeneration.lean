import DoroPilot.AssociatorCentrality

/-!
# Associativity on three generators of a finite Moufang loop

The three-letter induction is adapted from A. Drápal, *A simplified proof of Moufang's theorem*,
Proc. Amer. Math. Soc. 139 (2011), 93–98, Proposition 1, doi:10.1090/S0002-9939-2010-10501-4.
In the finite case positive words suffice. After the sandwich case, finiteness lets us solve a
right-division equation inside the set of word values and prove closure under multiplication.
-/

namespace Doro
namespace MoufangGeneration

variable {L : Type*} [MoufangLoop L]

private def Assoc (x y z : L) : Prop := (x * y) * z = x * (y * z)

private theorem Assoc.inv_right {x y z : L} (h : Assoc x y z) :
    Assoc x y (loopInv z) := associate_inv_right h

private theorem Assoc.cycle {x y z : L} (h : Assoc x y z) : Assoc y z x := associate_cyclic h

private theorem Assoc.inv_left {x y z : L} (h : Assoc x y z) :
    Assoc (loopInv x) y z := h.cycle.inv_right.cycle.cycle

private theorem Assoc.reverse {x y z : L} (h : Assoc x y z) : Assoc z y x := associate_reverse h

private theorem Assoc.left_middle {x s y : L} (h : Assoc x s y) : Assoc x (x * s) y := by
  have hg : Assoc (loopInv x) (x * s) y := by
    change (loopInv x * (x * s)) * y = loopInv x * ((x * s) * y)
    rw [loopInv_mul_cancel_left, h, loopInv_mul_cancel_left]
  simpa [loopInv_loopInv] using hg.inv_left

private theorem Assoc.right_middle {x s y : L} (h : Assoc x s y) : Assoc x (s * y) y := by
  have hg : Assoc x (s * y) (loopInv y) := by
    change (x * (s * y)) * loopInv y = x * ((s * y) * loopInv y)
    rw [← h, mul_loopInv_cancel_right, mul_loopInv_cancel_right]
  simpa [loopInv_loopInv] using hg.inv_right

private theorem Assoc.left_other {x s y : L} (h : Assoc x s y) : Assoc x (y * s) y := by
  change (x * (y * s)) * y = x * ((y * s) * y)
  rw [← h.reverse.cycle.cycle, MoufangLoop.moufang_right, MoufangLoop.flexible]

private theorem Assoc.right_other {x s y : L} (h : Assoc x s y) : Assoc x (s * x) y := by
  change (x * (s * x)) * y = x * ((s * x) * y)
  rw [← MoufangLoop.flexible, MoufangLoop.moufang_left, h.reverse.cycle]

private theorem Assoc.sandwich {x u z y : L} (hu : Assoc x u y) (hz : Assoc x z y) :
    Assoc x (Mperm z u) y := by
  let f := Rperm y * Lperm x
  let g := Lperm x * Rperm y
  let k : mlt L := ⟨f⁻¹ * g, mul_mem (inv_mem (mul_mem (Rperm_mem_mlt _) (Lperm_mem_mlt _)))
    (mul_mem (Lperm_mem_mlt _) (Rperm_mem_mlt _))⟩
  have hf (v : L) : k.val v = v ↔ Assoc x v y := by
    change f.symm (g v) = v ↔ _
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  have hk : k ∈ inn L := mem_inn_iff.mpr ((hf 1).mpr (by simp [Assoc, Loop.mul_one, Loop.one_mul]))
  apply (hf _).mp
  rw [inn_apply_Mperm hk, (hf _).mpr hz, (hf _).mpr hu]

private def word (g : Fin 3 → L) : List (Fin 3) → L
  | [] => 1
  | i :: u => g i * word g u

/-- Induct on the length of a positive middle word between two letters. When an end of the
word is one of the two outer letters, the four preceding associativity lemmas remove it. If
neither end qualifies, the two ends are the same third letter. The word is then a sandwich
around a shorter word. The inner mapping measuring the associativity of the outer letters fixes
the third letter and the shorter word, so it fixes the sandwich too. Simultaneously, appending
a letter on the right agrees with right multiplication. -/
private theorem wordAssoc (g : Fin 3 → L) (hbase : ∀ i j k, Assoc (g i) (g j) (g k))
    (w : List (Fin 3)) :
    (∀ i j, Assoc (g i) (word g w) (g j)) ∧
    ∀ i, word g (w ++ [i]) = word g w * g i := by
  induction w using (measure (fun l : List (Fin 3) => l.length)).wf.induction with
  | h w ih =>
    cases w with
    | nil =>
      constructor
      · intro i j
        simp [word, Assoc, Loop.one_mul, Loop.mul_one]
      · intro i
        simp [word, Loop.one_mul, Loop.mul_one]
    | cons f u =>
      have hu := ih u (by change u.length < (f :: u).length; simp)
      constructor
      · intro i j
        by_cases hij : i = j
        · subst j; exact MoufangLoop.flexible _ _
        by_cases hfi : f = i
        · subst f; exact (hu.1 i j).left_middle
        by_cases hfj : f = j
        · subst f; exact (hu.1 i j).left_other
        cases u using List.reverseRecOn with
        | nil => simpa [word, Loop.mul_one] using hbase i f j
        | append_singleton v l _ =>
          have hv := ih v (by change v.length < (f :: (v ++ [l])).length; simp)
          have hp := ih (f :: v) (by change (f :: v).length < (f :: (v ++ [l])).length; simp)
          have hend : word g (f :: (v ++ [l])) = word g (f :: v) * g l := hp.2 l
          by_cases hli : l = i
          · subst l; rw [hend]; exact (hp.1 i j).right_other
          by_cases hlj : l = j
          · subst l; rw [hend]; exact (hp.1 i j).right_middle
          have hfl : f = l := by omega
          subst l
          change Assoc (g i) (g f * word g (v ++ [f])) (g j)
          rw [hv.2 f]
          exact (hv.1 i j).sandwich (hbase i f j)
      · intro i
        change g f * word g (u ++ [i]) = (g f * word g u) * g i
        rw [hu.2 i]
        exact (hu.1 f i).symm

private theorem lettersAssoc {x y z : L} (h : Assoc x y z) :
    ∀ i j k : Fin 3, Assoc (![x,y,z] i) (![x,y,z] j) (![x,y,z] k) := by
  have hleft (a b : L) : Assoc a a b := by
    simpa only [Assoc, Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_left a 1 b
  have hright (a b : L) : Assoc a b b := by
    simpa only [Assoc, Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_right b 1 a
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact hleft _ _ | exact hright _ _ | exact MoufangLoop.flexible _ _ | exact h |
      exact h.cycle | exact h.cycle.cycle | exact h.reverse | exact h.reverse.cycle |
      exact h.reverse.cycle.cycle

/-- Each right translation by a generator permutes the finite set of positive word values.
Writing the second factor as a word value times that generator lets the Moufang identity strip
the first letter of the first factor. Induction identifies multiplication with concatenation. -/
private theorem word_mul [Finite L] (g : Fin 3 → L) (hb : ∀ i j k, Assoc (g i) (g j) (g k))
    (u v : List (Fin 3)) : word g u * word g v = word g (u ++ v) := by
  have appendLast := fun w i => (wordAssoc g hb w).2 i
  induction u generalizing v with
  | nil => exact Loop.one_mul _
  | cons i u ih =>
    let T := Set.range (word g)
    have hm : Set.MapsTo (Rperm (g i)) T T := by
      rintro _ ⟨l, rfl⟩
      exact ⟨l ++ [i], appendLast l i⟩
    have hsur := (Set.toFinite T).injOn_iff_bijOn_of_mapsTo hm |>.mp
      (Rperm (g i)).injective.injOn |>.surjOn
    obtain ⟨b, ⟨w, rfl⟩, hw⟩ := hsur (Set.mem_range_self v)
    change word g w * g i = word g v at hw
    have hw' : word g (w ++ [i]) = word g v := (appendLast w i).trans hw
    change (g i * word g u) * word g v = g i * word g (u ++ v)
    calc
      _ = (g i * word g u) * (word g w * g i) := by rw [hw]
      _ = g i * ((word g u * word g w) * g i) := MoufangLoop.moufang_mirror _ _ _
      _ = g i * word g ((u ++ w) ++ [i]) := by rw [ih w, appendLast]
      _ = g i * word g (u ++ v) := by rw [List.append_assoc, ← ih, hw', ih]

/-- The products of positive words in three associating generators form an associative
subloop. Finiteness is used to get inverse closure from injectivity of translations. -/
theorem associative_subloop_of_associating_triple [Finite L] {x y z : L}
    (h : (x * y) * z = x * (y * z)) :
    ∃ T : Set L, x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ 1 ∈ T ∧
      (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∧ (∀ a ∈ T, loopInv a ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, (a * b) * c = a * (b * c) := by
  let g : Fin 3 → L := ![x,y,z]
  have hb : ∀ i j k, Assoc (g i) (g j) (g k) := lettersAssoc h
  let T := Set.range (word g)
  have single (i : Fin 3) : g i ∈ T := ⟨[i], Loop.mul_one _⟩
  have one : 1 ∈ T := ⟨[], rfl⟩
  have mul (a : L) (ha : a ∈ T) (b : L) (hb' : b ∈ T) : a * b ∈ T := by
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb'
    exact ⟨u ++ v, (word_mul g hb u v).symm⟩
  refine ⟨T, single 0, single 1, single 2, one, mul, ?_, ?_⟩
  · intro a ha
    have hm : Set.MapsTo (Rperm a) T T := fun _ he => mul _ he _ ha
    have hs := ((Set.toFinite T).injOn_iff_bijOn_of_mapsTo hm).mp (Rperm a).injective.injOn
    obtain ⟨b, hbt, hb1⟩ := hs.surjOn one
    rwa [loopInv_eq_of_mul_eq_one_left (show b * a = 1 from hb1)]
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [word_mul g hb, word_mul g hb, word_mul g hb, word_mul g hb, List.append_assoc]

/-- **Finite Moufang theorem.** Three elements satisfying a single associative law generate
an associative subloop. -/
theorem finite_moufang_theorem [Finite L] {x y z : L} (h : (x * y) * z = x * (y * z))
    {a b c : L} (ha : LoopGenerated ({x, y, z} : Set L) a)
    (hb : LoopGenerated ({x, y, z} : Set L) b) (hc : LoopGenerated ({x, y, z} : Set L) c) :
    (a * b) * c = a * (b * c) := by
  obtain ⟨T, hx, hy, hz, h1, hmul, hinv, hassoc⟩ := associative_subloop_of_associating_triple h
  have contain {u : L} (hu : LoopGenerated ({x, y, z} : Set L) u) : u ∈ T := by
    induction hu with
    | one => exact h1
    | gen hu =>
      rcases hu with he | he | he
      · simpa only [he] using hx
      · simpa only [he] using hy
      · simpa only [Set.mem_singleton_iff.mp he] using hz
    | mul _ _ h₁ h₂ => exact hmul _ h₁ _ h₂
    | inv _ hu => exact hinv _ hu
  exact hassoc _ (contain ha) _ (contain hb) _ (contain hc)

/-- The three-generator associativity theorem in the whole generated loop. -/
theorem associative_of_generators [Finite L] {x y z : L}
    (hgen : ∀ t : L, LoopGenerated ({x, y, z} : Set L) t) (h : (x * y) * z = x * (y * z))
    (u v w : L) : (u * v) * w = u * (v * w) :=
  finite_moufang_theorem h (hgen u) (hgen v) (hgen w)

/-- The group structure on a finite loop generated by an associating triple, retaining the
given multiplication, identity, and loop inverse. -/
noncomputable abbrev groupOfGenerators [Finite L] {x y z : L}
    (hgen : ∀ t : L, LoopGenerated ({x, y, z} : Set L) t) (h : (x * y) * z = x * (y * z)) :
    Group L := by
  letI : Inv L := ⟨loopInv⟩
  exact Group.ofLeftAxioms (associative_of_generators hgen h) Loop.one_mul loopInv_mul

end MoufangGeneration
end Doro
