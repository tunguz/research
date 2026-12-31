import Turns.SeedMoment
import Turns.SeedDigits
import Mathlib.Data.Fintype.Fin

/-! # Computing the scalar trace through degree 74

The digit index of a walk with displacement (x,y,z) and length n is
743 n + x + 704 y + 743 z. Distinct displacements may share an index.
For even length at most 74, only (0,0,0) can reach digit 743 n.
The first transition has at most one history per fixed pair of states,
and each subsequent update combines at most four inputs. Consequently
every digit has multiplicity at most 4^73, below the base 2^148.

The recursion on six packed naturals is proved equal to the list-of-paths
recursion before the concrete table is checked by the kernel. By
`trace_positive` only three initial states need to be evaluated.
-/

namespace Turns.Seed

private def Reach (n : ℕ) (p : Site) : Prop :=
  p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ n ∧
  (p.1 + p.2.1 + p.2.2) % 2 = (n : ℤ) % 2

private theorem paths_reach (b : ℕ) (i : Ray) (n : ℕ) (v : Ray) (p : Site)
    (hp : p ∈ paths b i n v) : Reach n p := by
  induction n generalizing v p with
  | zero =>
    rw [paths] at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst p
      unfold Reach
      decide
    · simp at hp
  | succ n ih =>
    rw [paths] at hp
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    have h := ih u q hq
    unfold Reach at h ⊢
    fin_cases u <;> simp only [move] <;> omega

private def slot (n : ℕ) (p : Site) : ℕ :=
  (743 * (n : ℤ) + p.1 + 704 * p.2.1 + 743 * p.2.2).toNat

private theorem slot_origin {n : ℕ} {p : Site} (hn : n ≤ 74) (he : n % 2 = 0)
    (hp : Reach n p) : slot n p = 743 * n ↔ p = (0,0,0) := by
  rcases p with ⟨x,y,z⟩
  simp only [Reach,slot, Prod.mk.injEq] at hp ⊢
  constructor
  · intro h
    have e : x + 704*y + 743*z = 0 := by omega
    have l : x.natAbs + y.natAbs + z.natAbs ≤ 74 := Nat.le_trans hp.1 hn
    have q : y % 2 = 0 := by omega
    clear hp hn he h
    have hi : y + z ≥ -1 ∧ y + z ≤ 1 := by omega
    have hh : y + z = -1 ∨ y + z = 0 ∨ y + z = 1 := by omega
    rcases hh with hh|hh|hh
    · have yy : y = -19 := by clear q; omega
      omega
    · have yy : -1 ≤ y ∧ y ≤ 1 := by clear q; omega
      omega
    · have yy : y = 19 := by clear q; omega
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    omega

theorem trace_odd (bits n : ℕ) (hn : n % 2 = 1) : trace bits n = 0 := by
  have h (i : Ray) : (paths bits i n i).count (0,0,0) = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    have hp := (paths_reach _ _ _ _ _ h).2
    simp only at hp
    omega
  simp only [trace, h, Nat.add_zero]

private def sources (v : Ray) : List Ray :=
  match v with
  | 0 => [0,2,3,4]
  | 1 => [1,5]
  | 2 => [0,2,5]
  | 3 => [1,3,4,5]
  | 4 => [0,3,4]
  | 5 => [0,3,5]

private theorem sources_eq : ∀ v : Ray, incoming sBits v = sources v := by decide +kernel

private theorem length_bound (i : Ray) (n : ℕ) (v : Ray) :
    (paths sBits i (n+1) v).length ≤ 4^n := by
  induction n generalizing v with
  | zero =>
    exact (show ∀ i v : Ray, (paths sBits i 1 v).length ≤ 1 by decide +kernel) i v
  | succ n ih =>
    rw [paths, sources_eq, Nat.pow_succ]
    have ha := ih 0
    have hb := ih 1
    have hc := ih 2
    have hd := ih 3
    have he := ih 4
    have hf := ih 5
    fin_cases v <;>
      simp only [sources, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_map] <;> omega

private def jump (u : Ray) : ℕ :=
  match u with
  | 0 => 744
  | 1 => 742
  | 2 => 1447
  | 3 => 39
  | 4 => 1486
  | 5 => 0

private theorem slot_move {n : ℕ} {p : Site} (hp : Reach n p) (u : Ray) :
    slot (n+1) (move u p) = slot n p + jump u := by
  have h : 0 ≤ 743 * (n : ℤ) + p.1 + 704 * p.2.1 + 743 * p.2.2 := by
    have := hp.1
    omega
  clear hp
  fin_cases u <;> simp only [move, jump, slot] <;> omega

private theorem pack_move (i : Ray) (n : ℕ) (u : Ray) :
    encode (((paths sBits i n u).map (move u)).map (slot (n+1))) =
    encode ((paths sBits i n u).map (slot n)) <<< (148 * jump u) := by
  rw [← encode_shift, List.map_map, List.map_map]
  apply congrArg encode
  exact List.map_congr_left fun a ha => slot_move (paths_reach _ _ _ _ _ ha) _

private theorem count_origin (n : ℕ) (hn : n ≤ 74) (he : n % 2 = 0)
    (l : List Site) (hl : ∀ p ∈ l, Reach n p) :
    (l.map (slot n)).count (743 * n) = l.count (0,0,0) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := slot_origin hn he (hl p List.mem_cons_self)
    have hl' := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons]
    by_cases h : p = (0,0,0)
    · rw [hp.mpr h, h, List.count_cons_self, List.count_cons_self, hl']
    · rw [List.count_cons_of_ne (mt hp.mp h), List.count_cons_of_ne h, hl']

private structure Packed where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

private def advance (jump : Ray → ℕ) (w : Packed) : Packed :=
  let a := w.a <<< (148 * jump 0)
  let b := w.b <<< (148 * jump 1)
  let c := w.c <<< (148 * jump 2)
  let d := w.d <<< (148 * jump 3)
  let e := w.e <<< (148 * jump 4)
  let f := w.f <<< (148 * jump 5)
  ⟨a + (c + (d + e)), b + f, a + (c + f), b + (d + (e + f)), a + (d + e), a + (d + f)⟩

private def packed (i : Ray) : Nat → Packed
  | 0 => ⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0,
          if i = 3 then 1 else 0, if i = 4 then 1 else 0, if i = 5 then 1 else 0⟩
  | n+1 => advance jump (packed i n)

private def Packed.get (w : Packed) (v : Ray) : ℕ :=
  match v with
  | 0 => w.a
  | 1 => w.b
  | 2 => w.c
  | 3 => w.d
  | 4 => w.e
  | 5 => w.f

/-- Keep the shift sizes abstract while verifying the six update equations. -/
private theorem advance_eq (j : Ray → ℕ) (w : Packed) (l : Ray → List ℕ) (v : Ray)
    (hl : ∀ u, encode (l u) = w.get u <<< (148 * j u)) :
    (advance j w).get v = encode ((sources v).flatMap l) := by
  fin_cases v <;>
    simp only [sources, List.flatMap_cons, List.flatMap_nil, List.append_nil, encode_append, hl] <;>
    rfl

private theorem packed_eq (i : Ray) (n : ℕ) (v : Ray) :
    (packed i n).get v = encode ((paths sBits i n v).map (slot n)) := by
  induction n generalizing v with
  | zero =>
    revert i v
    decide +kernel
  | succ n ih =>
    rw [paths, sources_eq, packed, List.map_flatMap]
    apply advance_eq
    intro u
    rw [pack_move, ih]

private theorem diag_eq (i : Ray) (n : ℕ) (h : 0 < n) (hn : n ≤ 74) (he : n % 2 = 0) :
    (paths sBits i n i).count (0,0,0) = digit ((packed i n).get i) (743*n) := by
  rw [packed_eq, digit_encode, count_origin n hn he _ (paths_reach _ _ _ _)]
  rw [List.length_map]
  cases n with
  | zero => omega
  | succ k =>
    exact Nat.lt_of_le_of_lt (length_bound i k i) (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 4 > 0) (by omega : k ≤ 73)) (by decide))

private def packedTrace (n : ℕ) : ℕ :=
  let diag := fun i : Ray => digit ((packed i n).get i) (743 * n)
  2 * (diag 0 + diag 2 + diag 4)

private theorem packedTrace_eq (n : ℕ) (h : 0 < n) (hn : n ≤ 74) (he : n % 2 = 0) :
    trace sBits n = packedTrace n := by
  rw [trace_positive _ _ h]
  simp only [packedTrace, fun i => diag_eq i n h hn he]

/-- Exact scalar traces at lengths 2, 4, …, 74. -/
def traces : List ℕ :=
  [0, 0, 0, 8, 120, 984, 7168, 52712, 395064, 2989760, 22762036, 174335744, 1343683224,
   10418882376, 81227991180, 636359119752, 5007314093416, 39558558746424, 313658802007562,
   2495287586712368, 19911746989862896, 159337059400927144, 1278344375581747916,
   10280585337456381872, 82861144385523181920, 669235659030589470196, 5415530620723144219152,
   43901709224654367297632, 356492345351063120752568, 2899358063505875004469604,
   23615379238094885203654130, 192615659754363055033803080, 1573103271780947904535339120,
   12863527702435625207391593912, 105310322563338352134405185218, 863103532900598319335196705392,
   7081268999551519014924755126344]

set_option maxRecDepth 10000 in
private theorem packed_table : ∀ k : Fin 37, packedTrace (2 * k.val + 2) = traces[k.val]! :=
  by decide +kernel

theorem trace_table (k : ℕ) (hk : k < 37) : trace sBits (2 * k + 2) = traces[k]! := by
  rw [packedTrace_eq _ (by omega) (by omega) (by omega)]
  exact packed_table ⟨k,hk⟩

end Turns.Seed
