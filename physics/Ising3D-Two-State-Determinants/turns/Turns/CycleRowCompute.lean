import Turns.CycleRowPacked
import Turns.CycleRowIndex
import Turns.CycleRowOrbitCube

/-! # Packed closed and projected walks -/

namespace Turns.CycleRow.Fast
open Walk
open MvPolynomial (X)
open Residue (Poly)

/-- Evaluate a suffix with at least one remaining step. -/
def spatial (B w : ℕ) : ℕ → Ray → ℕ → Vector
  | 0, r, p => if shift r p = origin then first B w r root else 0
  | n+1, r, p =>
    match 1+p with
    | 0 => 0
    | p+1 => if pdist p > n+2 then 0 else
        extend B w r (fun s => spatial B w n s (shift r p))

def linear (B w : ℕ) (t : Ray) : ℕ → Ray → ℕ → Vector
  | 0, r, p => if (if r.2 then p-1 else p+1) = 24 then first B w r t else 0
  | n+1, r, p =>
    match 1+p with
    | 0 => 0
    | p+1 => extend B w r (fun s => linear B w t n s (if r.2 then p-1 else p+1))

theorem spatial_ok (B w n : ℕ) (r : Ray) (p : Site) (hp : distance p+n+1 ≤ 24) :
    Sound B w n (spatial B w n r (pack p)) (suffix X (n+1) r p) := by
  induction n generalizing p r with
  | zero =>
    have hh := (distance_step p r).1
    rw [spatial, ← pack_shift p (by omega), if_congr
      (pack_origin (-step r + p) (by omega)) rfl rfl]
    by_cases h : -step r + p = 0
    · simpa [suffix,h,apply_ite (prepend _ _ _),prepend_zero] using first_ok B w r root
    · simpa [suffix,h,prepend_zero] using Sound.zero B w 0
  | succ n ih =>
    rw [spatial, Nat.add_comm 1]
    dsimp only
    rw [pack_dist p (by omega)]
    split
    · rw [suffix_outside _ _ _ _ (by omega)]
      exact Sound.zero B w _
    · rw [suffix, ← pack_shift p (by omega)]
      apply extend_ok
      intro s
      have := (distance_step p r).1
      exact ih s _ (by omega)

theorem linear_ok (B w n : ℕ) (t r : Ray) (p : ℤ) (hp : p.natAbs+n+1 ≤ 24) :
    Sound B w n (linear B w t n r (p+24).toNat) (lineSuffix X t (n+1) r p) := by
  induction n generalizing p r with
  | zero =>
    have hh : ((if r.2 then (p+24).toNat-1 else (p+24).toNat+1) = 24) ↔
        -(if r.2 then (1 : ℤ) else -1) + p = 0 := by split <;> omega
    rw [linear, if_congr hh rfl rfl]
    by_cases h : -(if r.2 then (1 : ℤ) else -1) + p = 0
    · simpa [lineSuffix,h,apply_ite (prepend _ _ _),prepend_zero] using first_ok B w r t
    · simpa [lineSuffix,h,prepend_zero] using Sound.zero B w 0
  | succ n ih =>
    rw [linear, Nat.add_comm 1]
    dsimp only
    have hh : (if r.2 then (p+24).toNat-1 else (p+24).toNat+1) =
        (-(if r.2 then (1 : ℤ) else -1) + p + 24).toNat := by split <;> omega
    rw [lineSuffix,hh]
    apply extend_ok
    intro s
    exact ih s _ (by split <;> omega)

def packed (B w n : ℕ) := neg (spatial B w (n-1) root origin 0)
def projected (B w n : ℕ) (j : Fin 3) := neg (linear B w (j,true) (n-1) root 24 0)
def spin (B w n : ℕ) :=
  plus (plus (packed B w n) (projected B w n 1)) (projected B w n 2)

theorem packed_ok (B w n : ℕ) (hn : 0 < n) (hu : n ≤ 24) :
    Rep B w n (packed B w n) (rooted X n) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (spatial_ok B w n root 0 (by simp [distance]; omega)).p₀
    rw [rooted, two_mul]
    exact h.plus h

theorem projected_ok (B w n : ℕ) (j : Fin 3) (hn : 0 < n) (hu : n ≤ 24) :
    Rep B w n (projected B w n j) (lineRooted X n j) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (linear_ok B w n (j,true) root 0 (by simp; omega)).p₀
    rw [lineRooted, two_mul]
    exact h.plus h

theorem spin_ok (B w n : ℕ) (hn : 0 < n) (hu : n ≤ 24) :
    Rep B w n (spin B w n) (rooted X n + lineRooted X n 1 + lineRooted X n 2) :=
  ((packed_ok B w n hn hu).plus (projected_ok B w n 1 hn hu)).plus
    (projected_ok B w n 2 hn hu)

end Turns.CycleRow.Fast
