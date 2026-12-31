import Turns.CycleRowPacked
import Turns.CycleRowFlip
import Turns.CycleRowExt

/-! # Smaller trace evaluations for the high-degree rows

Use reflection in the two directions transverse to the root.  The
general substitution of the last two indeterminates also allows
interpolation in place of constructing an entire dense integer lift.
-/

namespace Turns.CycleRow.Fast
open Walk
open Residue (Var Poly)
open MvPolynomial (X)

def init (B w : ℕ) (cc dd : Slot) (r : Ray) : Vector :=
  let u : Vector := ![one,0,0,0]
  if r = root then left dd (a B w) (b B w) 0 u
  else if rev r = root then left dd cc (neg cc) 0 u
  else left dd (x B w) (y B w) (if root.1 = r.1+1 then one else neg one) u

/-- Ensure that all suffix calls have canonical direction arguments. -/
def choose (f : Ray → ℕ → Vector) (r : Ray) (p : ℕ) : Vector :=
  if r.1 = 0 then
    if r.2 then f (0,true) p else f (0,false) p
  else if r.1 = 1 then
    if r.2 then f (1,true) p else f (1,false) p
  else if r.2 then f (2,true) p else f (2,false) p

theorem choose_eq (f : Ray → ℕ → Vector) (r : Ray) (p : ℕ) :
    choose f r p = f r p := by
  rcases r with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

def branch (f : Ray → ℕ → Vector) (s : Ray) (q : ℕ) : Vector :=
  let t := canon s q
  choose f t.1 t.2

def fast (B w : ℕ) (cc dd : Slot) : ℕ → Ray → ℕ → Vector
  | 0, r, p => if shift r p = origin then init B w cc dd r else 0
  | n+1, r, p =>
    match 1 + shift r p with
    | 0 => 0
    | q+1 => if pdist q > n+1 then 0 else
      ext B w cc dd r (fun s => branch (fast B w cc dd n) s q)

def evaluate (B w n : ℕ) (cc dd : Slot) :=
  neg (fast B w cc dd (n-1) root origin 0)

variable {B w : ℕ} {cc dd : Slot}

theorem init_ok (z : Var → Poly) (r : Ray)
    (ha : Rep B w 1 (a B w) (z .a)) (hb : Rep B w 1 (b B w) (z .b))
    (hx : Rep B w 1 (x B w) (z .x)) (hy : Rep B w 1 (y B w) (z .y))
    (hc : Rep B w 1 cc (z .c)) (hd : Rep B w 2 dd (z .d)) :
    Sound B w 0 (init B w cc dd r) (prepend z r root start) := by
  simp only [init,prepend]
  split_ifs
  · exact first_aux' ha hb (Rep.zero _ _ _)
  · exact first_aux' hc hc.neg (Rep.zero _ _ _)
  · exact first_aux' hx hy (rep_one _ _)
  · exact first_aux' hx hy (rep_one _ _).neg

theorem fast_ok (z : Var → Poly) (n : ℕ) (r : Ray) (p : Site)
    (ha : Rep B w 1 (a B w) (z .a)) (hb : Rep B w 1 (b B w) (z .b))
    (hx : Rep B w 1 (x B w) (z .x)) (hy : Rep B w 1 (y B w) (z .y))
    (hc : Rep B w 1 cc (z .c)) (hd : Rep B w 2 dd (z .d))
    (hp : distance p+n+1 ≤ 24) :
    Sound B w n (fast B w cc dd n r (pack p)) (suffix z (n+1) r p) := by
  induction n generalizing p r with
  | zero =>
    have hh := (distance_step p r).1
    rw [fast, ← pack_shift p (by omega), if_congr
      (pack_origin (-step r + p) (by omega)) rfl rfl]
    by_cases h : -step r + p = 0
    · simpa [suffix,h,apply_ite (prepend _ _ _),prepend_zero] using
        init_ok z r ha hb hx hy hc hd
    · simpa [suffix,h,prepend_zero] using Sound.zero B w 0
  | succ n ih =>
    have hh := (distance_step p r).1
    rw [fast, ← pack_shift p (by omega), Nat.add_comm 1]
    dsimp only
    rw [pack_dist _ (by omega),suffix]
    split
    · rename_i h
      simp only [suffix_outside z (n+1) _ _ h, prepend_zero,
        Finset.sum_const_zero, Sound.zero]
    · apply ext_ok z r ha hb hx hy hc hd
      intro s
      obtain ⟨r',p',he,hdist,hs⟩ :=
        canon_ok z (n+1) s (-step r + p) (by omega)
      simp only [branch, he, choose_eq, ← hs]
      exact ih r' p' (by omega)

theorem evaluate_ok (B w n : ℕ) (cc dd : Slot) (σ : Poly →+* Poly)
    (ha : σ (X .a) = X .a) (hb : σ (X .b) = X .b)
    (hx : σ (X .x) = X .x) (hy : σ (X .y) = X .y)
    (hc : Rep B w 1 cc (σ (X .c))) (hd : Rep B w 2 dd (σ (X .d)))
    (hn : 0 < n) (hu : n ≤ 24) :
    Rep B w n (evaluate B w n cc dd) (σ (rooted X n)) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (fast_ok (σ ∘ X) n root 0 (by rw [Function.comp_apply, ha]; exact rep_a B w)
      (by rw [Function.comp_apply, hb]; exact rep_b _ _)
      (by rw [Function.comp_apply, hx]; exact rep_x _ _)
      (by rw [Function.comp_apply, hy]; exact rep_y _ _) hc hd
      (by simp [distance]; omega)).p₀
    rw [map_rooted, rooted, two_mul]
    exact h.plus h

end Turns.CycleRow.Fast
