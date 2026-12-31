import Turns.SeedMoment
import Turns.SeedPacking
import Turns.SeedPermutation
import Turns.SeedPressure
import Turns.SeedProduct

/-! # The binary seed through degree 74

`scalarD` is the logarithmic derivative in the Euler convention. The
integer recurrence determines each unit before reduction modulo two.
Squaring a unit modulo two doubles the indices. In particular the pressure
unit is needed only through degree 18 even though the scalar walk check
certifies integral coefficients all the way through degree 74.
-/

namespace Turns.Seed

/-- Coefficients of `t U' / U` for a scalar channel. -/
def scalarD (bits n : ℕ) : ℤ :=
  if n = 0 then 0 else -(trace bits n : ℤ)

private def tableD (n : ℕ) : ℤ :=
  if n = 0 ∨ n % 2 = 1 then 0 else -(traces[n/2-1]! : ℤ)

private theorem scalarD_eq (n : ℕ) (hn : n ≤ 74) : scalarD sBits n = tableD n := by
  by_cases h : n = 0
  · subst n
    rfl
  by_cases he : n % 2 = 1
  · simp [scalarD, tableD, he, trace_odd _ _ he]
  have e : n = 2*(n/2-1)+2 := by omega
  have t := trace_table (n/2-1) (by omega)
  rw [← e] at t
  simp [scalarD, tableD, h, he, t]

/-- Coefficients in the order 0, 2, …, 74. -/
private def scalarEven : List ℤ :=
  [1, 0, 0, 0, -1, -12, -82, -512, -3294, -21936, -149334, -1033142, -7251189, -51576664,
   -371288970, -2701286220, -19837637647, -146901579768, -1095999434486, -8232373568049,
   -62215146188585, -472807411961236, -3611440712915924, -27714136100750881, -213592049704597516,
   -1652678390302830942, -12834635280566268341, -100013028847892741440, -781817099954768779284,
   -6129670792010247090658, -48191372055049065794150, -379862250450266158496064,
   -3001505153345907877316825, -23770899905805565891992782, -188663791253841405227726855,
   -1500429176828723727685102851, -11955791089310532544964647143, -95440495559182068102601825490]

def scalarUnit (n : ℕ) : ℤ :=
  if n % 2 = 0 then scalarEven[n/2]?.getD 0 else 0

set_option maxRecDepth 10000 in
private theorem table_exp : ExpJet tableD scalarUnit 74 := by
  have h : ∀ i : Fin 75, (i.val : ℤ) * scalarUnit i.val =
      conv tableD scalarUnit i.val := by decide +kernel
  exact ⟨rfl, fun n hn => h ⟨n, Nat.lt_succ_of_le hn⟩⟩

theorem scalar_exp : ExpJet (scalarD sBits) scalarUnit 74 := by
  refine ⟨table_exp.1, fun n hn => ?_⟩
  rw [table_exp.2 n hn]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [scalarD_eq _ (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hn)]

theorem scalarD_perm : scalarD qBits = scalarD sBits := by
  ext n
  simp only [scalarD, trace_eq]

theorem scalar_exp_q : ExpJet (scalarD qBits) scalarUnit 74 := by
  rw [scalarD_perm]
  exact scalar_exp

theorem pressure_support (n : ℕ) (hn : n ≤ 18) :
    pressureUnit n % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0 := by
  have h : ∀ i : Fin 19, pressureUnit i.val % 2 =
      if i.val = 0 ∨ i.val = 4 ∨ i.val = 12 ∨ i.val = 16 then 1 else 0 := by
    decide +kernel
  exact h ⟨n, Nat.lt_succ_of_le hn⟩

theorem scalar_support (n : ℕ) (hn : n ≤ 37) :
    scalarUnit n % 2 = if n = 0 ∨ n = 8 ∨ n = 24 ∨ n = 32 then 1 else 0 := by
  have h : ∀ i : Fin 38, scalarUnit i.val % 2 =
      if i.val = 0 ∨ i.val = 8 ∨ i.val = 24 ∨ i.val = 32 then 1 else 0 := by
    decide +kernel
  exact h ⟨n, Nat.lt_succ_of_le hn⟩

theorem seed37 {a Λ : ℕ → ℤ} (ha : ExpJet (scalarD sBits) a 37)
    (hΛ : ∀ n ≤ 18, Λ n % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0)
    (n : ℕ) (hn : n ≤ 37) : a n % 2 = conv Λ Λ n % 2 := by
  have hu : ExpJet (scalarD sBits) scalarUnit 37 :=
    ⟨scalar_exp.1, fun k hk => scalar_exp.2 k (by omega)⟩
  rw [expJet_unique (by rfl) ha hu n hn, scalar_support n hn, square_mod_two, hΛ _ (by omega)]
  split_ifs <;> omega

theorem seed74_square {a Λ : ℕ → ℤ} (ha : ExpJet (scalarD sBits) a 37)
    (hΛ : ∀ n ≤ 18, Λ n % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0)
    (n : ℕ) (hn : n ≤ 74) :
    conv a a n % 2 = conv (conv Λ Λ) (conv Λ Λ) n % 2 := by
  rw [square_mod_two, square_mod_two, seed37 ha hΛ _ (by omega)]

/-- For any extensions satisfying the two channel equations through 74,
the product matches the fourth power of the target modulo two. -/
theorem seed74 {a b Λ : ℕ → ℤ} (ha : ExpJet (scalarD sBits) a 74)
    (hb : ExpJet (scalarD qBits) b 74)
    (hΛ : ∀ n ≤ 18, Λ n % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0)
    (n : ℕ) (hn : n ≤ 74) :
    conv a b n % 2 = conv (conv Λ Λ) (conv Λ Λ) n % 2 := by
  rw [scalarD_perm] at hb
  have h : conv a b n = conv a a n := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expJet_unique (by rfl) hb ha (n-k) (by omega)]
  rw [h]
  exact seed74_square ⟨ha.1, fun k hk => ha.2 k (by omega)⟩ hΛ n hn

theorem seed74_explicit (n : ℕ) (hn : n ≤ 74) :
    conv scalarUnit scalarUnit n % 2 =
      conv (conv pressureUnit pressureUnit) (conv pressureUnit pressureUnit) n % 2 :=
  seed74 scalar_exp scalar_exp_q pressure_support n hn

/-- The product satisfies the derivative recurrence for the twelve-state
Laurent symbol with the prescribed straight, reversal and turn blocks. -/
theorem seed_exp : ExpJet (fun n => if n = 0 then 0 else -Walk.moment seedBlocks n)
    (conv scalarUnit scalarUnit) 74 := by
  have h : (fun n => if n = 0 then 0 else -Walk.moment seedBlocks n) =
      (fun n => scalarD sBits n + scalarD qBits n) := by
    funext n
    by_cases hn : n = 0 <;> simp [hn, scalarD, seed_moment, trace_eq]
  rw [h]
  exact scalar_exp.product scalar_exp_q

end Turns.Seed
